import ImpurityComplexity.DrivenContinuum
import ImpurityComplexity.FloquetPeierls
import ImpurityComplexity.FloquetCost

/-! # Periodically driven bands in the continuum

Proposition 3(c) for the continuous bath with moving levels. `quadrature_nodes` is `quadrature`
with the half of each node recorded. One rule `q` with `O((1 + D) log² (1/ε))` complex momenta,
with the rates `ε_k(v)` frozen on `N` steps per leg, gives the correlator of the continuous bath
with levels `ε_x(v)` up to `4 η W² + 2 ℓ (1 + b) T² / N`, `η = ε + 24 K log (1/ε) ℓ_v T² / N`
(`floquet_moving`, Peierls band: `peierls_moving`). On `P + 1` folds, `floq_close` gives the
discrete baths assumed in `Folds.floq_cost`, so `floquet_cost_moving` needs no such hypothesis.
-/

namespace ImpurityComplexity.Floquet

open Complex Finset Metric MeasureTheory Sectorial AnalyticSectorial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Proposition 3(c), quadrature, with the nodes.** As `quadrature`; each node `k` also lies
    on the half where `Im ε̄_k ≤ 0`, with `D |Im k| ≤ 1/2`. -/
theorem quadrature_nodes {S : Finset ℝ} (hπ : Real.pi ∈ S) (hπ' : -Real.pi ∈ S)
    (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : ℂ → E) (ε0 εbar : ℂ → ℂ) (ψ : ℝ → ℂ → ℂ) (t D : ℝ), 0 ≤ D →
      Band S σ C r a Γ ε0 εbar ψ t D → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ l : List (ℂ × ℂ),
        (l.length : ℝ) ≤ K * (1 + D) * Real.log (1 / ε) ^ 2 ∧
        (∀ p ∈ l, p.1 ∈ band S σ ∧ D * |p.1.im| ≤ 1 / 2 ∧ (εbar p.1).im ≤ 0) ∧
        mass Γ l ≤ K * Real.log (1 / ε) ∧
        ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
          IntervalIntegrable (fun k : ℝ => kern Γ ε0 εbar ψ β u s s' k) volume (-Real.pi)
            Real.pi ∧
          ‖(∫ k in (-Real.pi)..Real.pi, kern Γ ε0 εbar ψ β u s s' k) -
            ruleSum l (kern Γ ε0 εbar ψ β u s s')‖ ≤ ε := by
  have hne : S.Nonempty := ⟨_, hπ⟩
  have hmin : S.min' hne = -Real.pi :=
    le_antisymm (S.min'_le _ hπ') (S.le_min' hne _ fun x hx => (abs_le.mp (hS x hx)).1)
  have hmax : S.max' hne = Real.pi :=
    le_antisymm (S.max'_le hne _ fun x hx => (abs_le.mp (hS x hx)).2) (S.le_max' _ hπ)
  obtain ⟨K0, hK0, hrule⟩ := rule (E := E) hne (C := 6 * C) (by positivity) hr ha
  refine ⟨K0 * (1 / σ + 2 * Real.pi + 1), by positivity,
    fun Γ ε0 εbar ψ t D hD B ε hε hε2 => ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = σ / (1 + 2 * Real.pi * σ * D) := ⟨_, rfl⟩
  have hden : 0 < 1 + 2 * Real.pi * σ * D := by positivity
  have hσ'0 : 0 < σ' := by rw [hσ']; positivity
  have hσ'σ : σ' ≤ σ := by
    rw [hσ', div_le_iff₀ hden]
    have : 0 ≤ σ * (2 * Real.pi * σ * D) := by positivity
    nlinarith
  have hσ'D : σ' * Real.pi * D ≤ 1 / 2 := by
    rw [hσ', div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
  have hinv : 1 / σ' ≤ (1 / σ + 2 * Real.pi + 1) * (1 + D) := by
    have e : 1 / σ' = 1 / σ + 2 * Real.pi * D := by rw [hσ']; field_simp
    rw [e]
    have : 0 ≤ 1 / σ * D := by positivity
    nlinarith
  obtain ⟨v, hv1, hv2⟩ : ∃ v : ℝ → ℝ, (∀ x, v x = 1 ∨ v x = -1) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y →
      (∀ s ∈ S, s ≤ x ∨ y ≤ s) → ∀ z ∈ band S σ, x < z.re → z.re < y → v x * z.im ≤ 0 →
        (εbar z).im ≤ 0 := by
    have : ∀ x : ℝ, ∃ w : ℝ, (w = 1 ∨ w = -1) ∧ ∀ y ∈ S, x ∈ S → x < y →
        (∀ s ∈ S, s ≤ x ∨ y ≤ s) → ∀ z ∈ band S σ, x < z.re → z.re < y → w * z.im ≤ 0 →
          (εbar z).im ≤ 0 := by
      intro x
      by_cases h : ∃ y ∈ S, x ∈ S ∧ x < y ∧ ∀ s ∈ S, s ≤ x ∨ y ≤ s
      · obtain ⟨y, hy, hx, hxy, hc⟩ := h
        obtain ⟨w, hw, hw2⟩ := B.half x hx y hy hxy hc
        refine ⟨w, hw, fun y' hy' _ hxy' hc' => ?_⟩
        have : y' = y := le_antisymm ((hc' y hy).resolve_left (not_le.mpr hxy))
          ((hc y' hy').resolve_left (not_le.mpr hxy'))
        subst this
        exact hw2
      · exact ⟨1, Or.inl rfl, fun y hy hx hxy hc => absurd ⟨y, hy, hx, hxy, hc⟩ h⟩
    choose v hv using this
    exact ⟨v, fun x => (hv x).1, fun x hx y hy hxy hc => (hv x).2 y hy hx hxy hc⟩
  obtain ⟨l, hlen, hnodes, hfam⟩ := hrule σ' hσ'0 (hσ'σ.trans hσ1) v (fun x _ => hv1 x) ε hε hε2
  rw [hmin, hmax] at hfam
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hΓ : Fam S σ' (6 * C) r a v Γ := fun x hx y hy hxy hc => by
    refine ⟨B.diffΓ.mono fun z hz => (dia_band hS hx hy hc hσ'0 hσ'σ hz).1, fun z hz _ => ?_⟩
    obtain ⟨b1, b2, b3, b4, -⟩ := dia_band hS hx hy hc hσ'0 hσ'σ hz
    refine (B.norm_le_maj b1).trans ?_
    rw [b2]
    exact maj_mono (by linarith) (le_min (by linarith) (by linarith))
  refine ⟨l, ?_, fun p hp => ?_, ?_, fun β u s s' hu huβ hs' hss hst => ?_⟩
  · calc (l.length : ℝ) ≤ K0 / σ' * Real.log (1 / ε) ^ 2 := hlen
      _ = K0 * (1 / σ') * Real.log (1 / ε) ^ 2 := by ring
      _ ≤ K0 * ((1 / σ + 2 * Real.pi + 1) * (1 + D)) * Real.log (1 / ε) ^ 2 := by gcongr
      _ = _ := by ring
  · obtain ⟨x, hx, y, hy, hxy, hc, hpd, hvn⟩ := hnodes p hp
    obtain ⟨b1, -, b3, b4, b5⟩ := dia_band hS hx hy hc hσ'0 hσ'σ hpd
    have hm := (mem_dia hσ'0).mp hpd
    refine ⟨b1, ?_, hv2 x hx y hy hxy hc p.1 b1 b3 b4 hvn.le⟩
    calc D * |p.1.im| ≤ D * (σ' * md x y p.1.re) := by gcongr
      _ ≤ D * (σ' * Real.pi) := by gcongr
      _ ≤ 1 / 2 := by linarith
  · refine (hfam Γ hΓ).2.1.trans ?_
    have : K0 * Real.log (1 / ε) * 1 ≤ K0 * Real.log (1 / ε) * (1 / σ + 2 * Real.pi + 1) :=
      mul_le_mul_of_nonneg_left (by have : 0 < 1 / σ := by positivity
                                    linarith) (by positivity)
    linarith
  have hfk : Fam S σ' (6 * C) r a v (kern Γ ε0 εbar ψ β u s s') := fun x hx y hy hxy hc => by
    refine ⟨(B.diff_kern hu huβ ⟨hs'.trans hss, hst⟩ ⟨hs', hss.trans hst⟩).mono
      fun z hz => (dia_band hS hx hy hc hσ'0 hσ'σ hz).1, fun z hz hw => ?_⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := dia_band hS hx hy hc hσ'0 hσ'σ hz
    have hm := (mem_dia hσ'0).mp hz
    have hD' : D * |z.im| ≤ 1 / 2 := by
      calc D * |z.im| ≤ D * (σ' * md x y z.re) := by gcongr
        _ ≤ D * (σ' * Real.pi) := by gcongr
        _ ≤ 1 / 2 := by linarith
    refine (B.norm_kern_le hu huβ hs' hss hst b1 hD' (hv2 x hx y hy hxy hc z b1 b3 b4 hw)).trans ?_
    rw [maj_mul, ← b2]
    gcongr
    exact B.norm_le_maj b1
  obtain ⟨c1, -, c3⟩ := hfam _ hfk
  exact ⟨c1, c3⟩


end ImpurityComplexity.Floquet

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords Thermofield Sectorial DiscreteModel ComplexConjugate
  MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m : ℕ} {β : ℝ}

/-! ## The auxiliary modes of a rule for a driven band -/

/-- The rates of the auxiliary modes: the band `ε_k(v)` at the nodes of `q`. -/
def floqW (q : List (ℂ × ℂ)) (εc : ℝ → ℂ → ℂ) (v : ℝ) (k : Lex (Fin q.length × Fin m)) : ℂ :=
  εc v (Folds.knode q k)

lemma floqFam_KD' (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (ε0 φ : ℂ → ℂ)
    (α α' : Fin m) (u : ℝ) :
    (Folds.floqFam Γ ε0 q).KD β α α' (fun k => φ (Folds.knode q k)) u =
      ruleSum q (fun z => (gu β u (ε0 z) * Complex.exp (-Complex.I * φ z)) • Γ z) α α' :=
  Folds.floqFam_KD Γ ε0 q β u φ α α'

lemma phA_node {I : Type*} (F : ℝ → ℂ → ℂ) (g : I → ℂ) (s : ℝ) (k : I) :
    ∀ r : List (Step m × ℝ), phA (r.map fun x => (x.1, fun k => F x.2 (g k))) s k =
      phA (r.map fun x => (x.1, fun _ : Unit => F x.2 (g k))) s ()
  | [] => by simp [phA]
  | x :: r => by
    have ih := phA_node F g s k r
    simp only [List.map_cons, phA, Pi.add_apply, Pi.smul_apply, durA, List.map_map,
      Function.comp_def, ih]

/-- The phase of the rate `ε_z(v)` frozen on `N` steps per leg. -/
noncomputable def frz (N : ℕ) (l : List (Leg m)) (εc : ℝ → ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  phA (coarse N (fun v (_ : Unit) => εc v z) l) s ()

lemma phA_floqW (N : ℕ) (q : List (ℂ × ℂ)) (εc : ℝ → ℂ → ℂ) (l : List (Leg m)) (s : ℝ)
    (k : Lex (Fin q.length × Fin m)) :
    phA (coarse N (floqW q εc) l) s k = frz N l εc s (Folds.knode q k) :=
  phA_node εc (Folds.knode q) s k (sched N l)

/-- The frozen phase follows `∫₀ˢ ε_z`, if `ε_z` is Lipschitz in time. -/
lemma frz_track {εc : ℝ → ℂ → ℂ} {z : ℂ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ∀ v v', ‖εc v z - εc v' z‖ ≤ ℓ * |v - v'|) {N : ℕ} (hN : N ≠ 0) {l : List (Leg m)}
    {T : ℝ} (hlT : durL l ≤ T) {s : ℝ} (hs : 0 ≤ s) (hsl : s ≤ durL l) :
    ‖frz N l εc s z - ∫ v in (0 : ℝ)..s, εc v z‖ ≤ ℓ * T ^ 2 / N := by
  have hT0 : 0 ≤ T := (durL_nonneg l).trans hlT
  have hgT : ∀ g ∈ l, g.t ≤ T := fun g hg => le_trans (List.single_le_sum (fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg) _
      (List.mem_map_of_mem (f := Leg.t) hg)) hlT
  have tr := coarse_track hN (fun v (_ : Unit) => εc v z) () hℓ h l hgT
  have hd : s ≤ durA (coarse N (fun v (_ : Unit) => εc v z) l) := by
    rw [durA_coarse hN]; exact hsl
  have hc : Continuous fun v => εc v z :=
    (LipschitzWith.of_dist_le_mul (K := ℓ.toNNReal) fun v v' => by
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hℓ]; exact h v v').continuous
  refine (phA_track hc (by positivity) _ tr s hs hd).trans ?_
  have : s ≤ T := hsl.trans hlT
  rw [show ℓ * T ^ 2 / N = ℓ * T / N * T by ring]
  gcongr

lemma norm_exp_sub_le' {a b : ℂ} {c δ : ℝ} (ha : ‖Complex.exp a‖ ≤ c) (hab : ‖b - a‖ ≤ δ)
    (hδ : δ ≤ 1) : ‖Complex.exp b - Complex.exp a‖ ≤ c * (2 * δ) := by
  have e : Complex.exp b - Complex.exp a = Complex.exp a * (Complex.exp (b - a) - 1) := by
    rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
  rw [e, norm_mul]
  have h1 := Complex.norm_exp_sub_one_le (hab.trans hδ)
  have h0 : 0 ≤ ‖Complex.exp a‖ := norm_nonneg _
  have h2 : 2 * ‖b - a‖ ≤ 2 * δ := by linarith
  have := norm_nonneg (Complex.exp (b - a) - 1)
  calc _ ≤ c * ‖Complex.exp (b - a) - 1‖ := by gcongr
    _ ≤ c * (2 * δ) := by
      have hc : 0 ≤ c := h0.trans ha
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hc

section rule
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma ruleSum_sub' (l : List (ℂ × ℂ)) (f g : ℂ → E) :
    ruleSum l f - ruleSum l g = ruleSum l (f - g) := by
  induction l with
  | nil => simp [ruleSum]
  | cons p l ih =>
    simp only [ruleSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, Pi.sub_apply, smul_sub]; abel

lemma norm_ruleSum_mass {F : Type*} [NormedAddCommGroup F] (l : List (ℂ × ℂ)) (f : ℂ → E)
    (Γ : ℂ → F) {c : ℝ} (h : ∀ p ∈ l, ‖f p.1‖ ≤ c * ‖Γ p.1‖) :
    ‖ruleSum l f‖ ≤ c * mass Γ l := by
  induction l with
  | nil => simp [ruleSum, mass]
  | cons p l ih =>
    have ih' := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hp := h p List.mem_cons_self
    simp only [ruleSum, mass, List.map_cons, List.sum_cons] at ih' ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have := norm_nonneg p.2
    calc _ ≤ ‖p.2‖ * (c * ‖Γ p.1‖) + c * (List.map (fun p => ‖p.2‖ * ‖Γ p.1‖) l).sum := by
          gcongr
      _ = _ := by ring

end rule

section band
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Finset ℝ} {σ C r a t D : ℝ} {Γ : ℂ → E} {ε0 εbar : ℂ → ℂ} {ψ : ℝ → ℂ → ℂ}

/-- The phase factor is at most `3` on the good half. -/
lemma norm_exp_phase (B : Floquet.Band S σ C r a Γ ε0 εbar ψ t D) {s s' : ℝ} (hs' : 0 ≤ s')
    (hss : s' ≤ s) (hst : s ≤ t) {z : ℂ} (hz : z ∈ Floquet.band S σ) (hD : D * |z.im| ≤ 1 / 2)
    (hbar : (εbar z).im ≤ 0) :
    ‖Complex.exp (-Complex.I * (Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z))‖ ≤ 3 := by
  have a1 := B.im_ψ ⟨hs'.trans hss, hst⟩ hz
  have a2 := B.im_ψ ⟨hs', hss.trans hst⟩ hz
  have h2 : ‖Complex.exp (-Complex.I * (Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z))‖
      ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have e : (-Complex.I * (Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z)).re =
        (εbar z).im * (s - s') + (ψ s z).im - (ψ s' z).im := by
      simp [Floquet.phase]; ring
    rw [e]
    have : (εbar z).im * (s - s') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbar (by linarith)
    linarith [le_abs_self (ψ s z).im, neg_abs_le (ψ s' z).im]
  have h3 := Real.exp_one_lt_d9
  linarith

end band

/-! ## The kernel of the rule -/

section kernel
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {εc : ℝ → ℂ → ℂ} {εbar : ℂ → ℂ} {ψ : ℝ → ℂ → ℂ}

/-- The levels on the real axis: level `x` has energy `Re ε_x(v)` at time `v`. -/
def lev (εc : ℝ → ℂ → ℂ) (x v : ℝ) : ℝ := (εc v x).re

/-- **The driven family is the momentum integral of `kern`**, if `Γ` vanishes off `[-π, π]`, the
    band is real on the axis and its primitive is the phase `Φ`. -/
lemma drivenFam_floq (hsupp : ∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0)
    (hreal : ∀ v x : ℝ, (εc v x).im = 0) {ℓv : ℝ}
    (hlipR : ∀ x v v' : ℝ, |(εc v x).re - (εc v' x).re| ≤ ℓv * |v - v'|)
    (hint : ∀ (z : ℂ) (s s' : ℝ),
      ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z)
    (β u s s' : ℝ) :
    Rescaled.drivenFam Γ β u (lev εc) s s' =
      ∫ k in (-Real.pi)..Real.pi, Floquet.kern Γ (εc 0) εbar ψ β u s s' k := by
  have hpt : ∀ x : ℝ, (gu β u (lev εc x 0 : ℂ) * Complex.exp (-Complex.I *
      ((Rescaled.prim (lev εc x) s - Rescaled.prim (lev εc x) s' : ℝ) : ℂ))) • Γ x =
        Floquet.kern Γ (εc 0) εbar ψ β u s s' x := by
    intro x
    have e0 : ∀ v, ((lev εc x v : ℝ) : ℂ) = εc v x := fun v =>
      Complex.ext rfl (by rw [Complex.ofReal_im, hreal])
    have hf : Continuous (lev εc x) := lip_cont (hlipR x)
    have e1 : ((Rescaled.prim (lev εc x) s - Rescaled.prim (lev εc x) s' : ℝ) : ℂ) =
        Floquet.phase εbar ψ s x - Floquet.phase εbar ψ s' x := by
      rw [← hint, Rescaled.prim, Rescaled.prim, intervalIntegral.integral_interval_sub_left
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), ← intervalIntegral.integral_ofReal]
      simp only [e0]
    rw [Floquet.kern, e0, e1]
  have h0 : ∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi →
      Floquet.kern Γ (εc 0) εbar ψ β u s s' x = 0 := fun x hx => by
    rw [Floquet.kern, hsupp x hx, smul_zero]
  unfold Rescaled.drivenFam
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero h0]

variable {S : Finset ℝ} {σ C r a t D : ℝ}

/-- **The rule with perturbed phases.** If the rule `q` reproduces the momentum integral of
    `kern` up to `ε`, its nodes lie on the good halves, and at each node the phase `φ` is within
    `δ ≤ 1` of `Φ(s) - Φ(s')`, the rule with the phases `φ` reproduces the driven family of the
    continuous bath up to `ε + 12 δ M`, `M` the mass of the rule. -/
lemma rule_phase (B : Floquet.Band S σ C r a Γ (εc 0) εbar ψ t D) {q : List (ℂ × ℂ)} {ε : ℝ}
    (hq : ∀ p ∈ q, p.1 ∈ Floquet.band S σ ∧ D * |p.1.im| ≤ 1 / 2 ∧ (εbar p.1).im ≤ 0)
    (hqε : ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
      ‖(∫ k in (-Real.pi)..Real.pi, Floquet.kern Γ (εc 0) εbar ψ β u s s' k) -
        ruleSum q (Floquet.kern Γ (εc 0) εbar ψ β u s s')‖ ≤ ε)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0)
    (hreal : ∀ v x : ℝ, (εc v x).im = 0) {ℓv : ℝ}
    (hlipR : ∀ x v v' : ℝ, |(εc v x).re - (εc v' x).re| ≤ ℓv * |v - v'|)
    (hint : ∀ (z : ℂ) (s s' : ℝ),
      ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z)
    {s s' u : ℝ} (hs' : 0 ≤ s') (hss : s' ≤ s) (hst : s ≤ t) (hu : 0 ≤ u) (huβ : u ≤ β)
    {φ : ℂ → ℂ} {δ : ℝ} (hδ : δ ≤ 1)
    (hφ : ∀ p ∈ q, ‖φ p.1 - (Floquet.phase εbar ψ s p.1 - Floquet.phase εbar ψ s' p.1)‖ ≤ δ) :
    ‖ruleSum q (fun z => (gu β u (εc 0 z) * Complex.exp (-Complex.I * φ z)) • Γ z) -
      Rescaled.drivenFam Γ β u (lev εc) s s'‖ ≤ ε + 12 * δ * mass Γ q := by
  rw [drivenFam_floq hsupp hreal hlipR hint]
  set FN : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z => (gu β u (εc 0 z) *
    Complex.exp (-Complex.I * φ z)) • Γ z
  set Kf := Floquet.kern Γ (εc 0) εbar ψ β u s s'
  have e : ruleSum q FN - ∫ k in (-Real.pi)..Real.pi, Kf k =
      ruleSum q (FN - Kf) + (ruleSum q Kf - ∫ k in (-Real.pi)..Real.pi, Kf k) := by
    rw [← ruleSum_sub']; abel
  rw [e]
  have b1 : ‖ruleSum q Kf - ∫ k in (-Real.pi)..Real.pi, Kf k‖ ≤ ε := by
    rw [norm_sub_rev]; exact hqε β u s s' hu huβ hs' hss hst
  have b2 : ‖ruleSum q (FN - Kf)‖ ≤ 12 * δ * mass Γ q := by
    refine norm_ruleSum_mass q _ Γ fun p hp => ?_
    obtain ⟨hz, hD, hbar⟩ := hq p hp
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hφ p hp)
    set z := p.1
    have hg := norm_gu_le hu huβ (B.sect z hz)
    have hθ : ‖-Complex.I * φ z -
        -Complex.I * (Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z)‖ ≤ δ := by
      rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hφ p hp
    have hx := norm_exp_sub_le' (norm_exp_phase B hs' hss hst hz hD hbar) hθ hδ
    have e3 : (FN - Kf) z = (gu β u (εc 0 z) * (Complex.exp (-Complex.I * φ z) -
          Complex.exp (-Complex.I * (Floquet.phase εbar ψ s z -
            Floquet.phase εbar ψ s' z)))) • Γ z := by
      simp only [Pi.sub_apply, FN, Kf, Floquet.kern, mul_sub, sub_smul]
    rw [e3, norm_smul, norm_mul]
    have := norm_nonneg (Γ z)
    calc _ ≤ 2 * (3 * (2 * δ)) * ‖Γ z‖ := by gcongr
      _ = 12 * δ * ‖Γ z‖ := by ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 12 * δ * mass Γ q + ε := add_le_add b2 b1
    _ = _ := by ring

/-- **Kernel of the rule with frozen rates.** With the rates `ε_{k_j}(v)` frozen on `N` steps
    per leg, the auxiliary modes of the rule reproduce the driven kernel of the continuous bath up
    to `ε + 24 M ℓ_v T² / N`, `M` the mass of the rule. -/
lemma floq_kernel (B : Floquet.Band S σ C r a Γ (εc 0) εbar ψ t D) {q : List (ℂ × ℂ)} {ε : ℝ}
    (hq : ∀ p ∈ q, p.1 ∈ Floquet.band S σ ∧ D * |p.1.im| ≤ 1 / 2 ∧ (εbar p.1).im ≤ 0)
    (hqε : ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
      ‖(∫ k in (-Real.pi)..Real.pi, Floquet.kern Γ (εc 0) εbar ψ β u s s' k) -
        ruleSum q (Floquet.kern Γ (εc 0) εbar ψ β u s s')‖ ≤ ε)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0)
    (hreal : ∀ v x : ℝ, (εc v x).im = 0) {ℓv : ℝ} (hℓv : 0 ≤ ℓv)
    (hlipR : ∀ x v v' : ℝ, |(εc v x).re - (εc v' x).re| ≤ ℓv * |v - v'|)
    (hlipB : ∀ z ∈ Floquet.band S σ, ∀ v v', ‖εc v z - εc v' z‖ ≤ ℓv * |v - v'|)
    (hint : ∀ (z : ℂ) (s s' : ℝ),
      ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z)
    {N : ℕ} (hN : N ≠ 0) {l : List (Leg m)} {T : ℝ} (hlT : durL l ≤ T) (hTt : T ≤ t)
    (hδ : 2 * (ℓv * T ^ 2 / N) ≤ 1) {s s' u : ℝ} (hs' : 0 ≤ s') (hss : s' ≤ s)
    (hsl : s ≤ durL l) (hu : 0 ≤ u) (huβ : u ≤ β) (α α' : Fin m) :
    ‖(Folds.floqFam Γ (εc 0) q).KD β α α' (phA (coarse N (floqW q εc) l) s -
        phA (coarse N (floqW q εc) l) s') u - Rescaled.drivenFam Γ β u (lev εc) s s' α α'‖ ≤
      ε + 12 * (2 * (ℓv * T ^ 2 / N)) * mass Γ q := by
  have hst : s ≤ t := (hsl.trans hlT).trans hTt
  have hph : (phA (coarse N (floqW (m := m) q εc) l) s - phA (coarse N (floqW q εc) l) s') =
      fun k => frz N l εc s (Folds.knode q k) - frz N l εc s' (Folds.knode q k) := by
    funext k; rw [Pi.sub_apply, phA_floqW, phA_floqW]
  rw [hph, floqFam_KD' (φ := fun z => frz N l εc s z - frz N l εc s' z), ← Matrix.sub_apply]
  refine (norm_apply_le_l2_opNorm _ α α').trans ?_
  refine rule_phase B hq hqε hsupp hreal hlipR hint hs' hss hst hu huβ hδ fun p hp => ?_
  have hL := hlipB p.1 (hq p hp).1
  have t1 := frz_track hℓv hL hN hlT (hs'.trans hss) hsl
  have t2 := frz_track hℓv hL hN hlT hs' (hss.trans hsl)
  rw [hint p.1 s 0] at t1
  rw [hint p.1 s' 0] at t2
  have e2 : frz N l εc s p.1 - frz N l εc s' p.1 -
      (Floquet.phase εbar ψ s p.1 - Floquet.phase εbar ψ s' p.1) =
      (frz N l εc s p.1 - (Floquet.phase εbar ψ s p.1 - Floquet.phase εbar ψ 0 p.1)) -
      (frz N l εc s' p.1 - (Floquet.phase εbar ψ s' p.1 - Floquet.phase εbar ψ 0 p.1)) := by ring
  rw [e2]
  refine (norm_sub_le _ _).trans ?_
  linarith

end kernel

/-! ## Proposition 3(c) in the continuum -/

/-- **Proposition 3(c) for the continuous bath with moving levels.** Let the band `ε_k(v)` satisfy
    the hypotheses `Band` of Proposition 3(c) on `[0, t]`, with `∫_{s'}^s ε_k = Φ_k(s) - Φ_k(s')`,
    real on the axis, Lipschitz in time with constant `ℓ_v` on the sectors and the axis, and in
    `x` with constant `ℓ_x`; let `Γ` vanish off `[-π, π]`. Then one rule `q` with
    `K (1 + D) log² (1/ε)` complex momenta serves every contour of length `T ≤ t`: its auxiliary
    modes, with the rates `ε_{k_j}(v)` frozen on `N` steps per leg, give the correlator `c` of the
    continuous bath with levels `Re ε_x(v)` up to `4 η W² + 2 ℓ (1 + b) T² / N`,
    `W = 4 m (T + β)`, for `η ≥ ε + 24 K log (1/ε) ℓ_v T² / N`. -/
theorem floquet_moving {S : Finset ℝ} (hπ : Real.pi ∈ S) (hπ' : -Real.pi ∈ S)
    (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (εc : ℝ → ℂ → ℂ) (εbar : ℂ → ℂ)
      (ψ : ℝ → ℂ → ℂ) (t D ℓx ℓv : ℝ), 0 ≤ D → 0 ≤ ℓv →
      Floquet.Band S σ C r a Γ (εc 0) εbar ψ t D →
      Integrable (fun x : ℝ => Γ x) → (∀ x : ℝ, (Γ x).PosSemidef) →
      (∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0) →
      (∀ (z : ℂ) (s s' : ℝ),
        ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z) →
      (∀ v x : ℝ, (εc v x).im = 0) →
      (∀ x y : ℝ, ∀ v ∈ Set.Icc 0 t, |(εc v x).re - (εc v y).re| ≤ ℓx * |x - y|) →
      (∀ z : ℂ, (z ∈ Floquet.band S σ ∨ z.im = 0) → ∀ v v',
        ‖εc v z - εc v' z‖ ≤ ℓv * |v - v'|) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * (1 + D) * Real.log (1 / ε) ^ 2 ∧
        ∀ (β T ℓ : ℝ) (h₀ : IOp m) (l : List (Leg m)) (c : ℂ), 0 < β → T ≤ t →
        pp m * h₀ = h₀ * pp m → h₀.IsHermitian → 0 ≤ ℓ → (∀ g ∈ l, g.Good ℓ) → durL l ≤ T →
        IsDrivenCorrC Γ (lev εc) β T h₀ l c →
        ∀ (N : ℕ) (η : ℝ), N ≠ 0 → 2 * (ℓv * T ^ 2 / N) ≤ 1 →
        ε + 24 * K * Real.log (1 / ε) * (ℓv * T ^ 2 / N) ≤ η →
        η * (4 * m * (T + β)) ^ 2 < 1 / 4 →
        auxValD (Folds.floqFam Γ (εc 0) q) β h₀ [] ≠ 0 ∧
          ‖auxCorrD (Folds.floqFam Γ (εc 0) q) β h₀ (coarse N (floqW q εc) l) - c‖ ≤
            4 * (η * (4 * m * (T + β)) ^ 2) + 2 * (ℓ * (1 + Folds.bΓ Γ) * T ^ 2 / N) := by
  obtain ⟨K, hK, hQ⟩ := Floquet.quadrature_nodes
    (E := Matrix (Fin m) (Fin m) ℂ) hπ hπ' hS hσ hσ1 hC hr ha
  refine ⟨K, hK, fun Γ εc εbar ψ t D ℓx ℓv hD hℓv B hi hp hsupp hint hreal hx hlip ε hε hε2 => ?_⟩
  obtain ⟨q, hlen, hnodes, hmass, hqε⟩ := hQ Γ (εc 0) εbar ψ t D hD B ε hε hε2
  refine ⟨q, hlen, fun β T ℓ h₀ l c hβ hTt H hh hℓ hl hlT hc N η hN hδ hη hs => ?_⟩
  have hT0 : 0 ≤ T := (durL_nonneg l).trans hlT
  have hlipR : ∀ x v v' : ℝ, |(εc v x).re - (εc v' x).re| ≤ ℓv * |v - v'| := fun x v v' => by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hlip x (Or.inr (Complex.ofReal_im x)) v v')
  have hA : Approximable Γ (lev εc) β T := approximable hi hp hT0 hℓv
    (fun x y v hv => hx x y v ⟨hv.1, hv.2.trans hTt⟩) (fun x v v' => by
      refine (hlipR x v v').trans ?_
      have := mul_nonneg (mul_nonneg hℓv (abs_nonneg x)) (abs_nonneg (v - v'))
      linarith [show ℓv * (1 + |x|) * |v - v'| = ℓv * |v - v'| + ℓv * |x| * |v - v'| by ring])
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hη0 : 0 ≤ η := by
    have : 0 ≤ 24 * K * Real.log (1 / ε) * (ℓv * T ^ 2 / N) := by positivity
    linarith
  refine continuum_moving (Folds.floqFam Γ (εc 0) q) hi hA hβ H hh hℓ hl hlT hc _ hN hη0 hs ?_
  intro α α' s s' u h1 h2 h3 h4 h5
  refine (floq_kernel B hnodes (fun β u s s' a1 a2 a3 a4 a5 => (hqε β u s s' a1 a2 a3 a4 a5).2)
    hsupp hreal hℓv hlipR (fun z hz => hlip z (Or.inl hz)) hint hN hlT hTt hδ h1 h2 h3 h4 h5
    α α').trans (le_trans ?_ hη)
  have : 0 ≤ ℓv * T ^ 2 / N := by positivity
  have := mul_le_mul_of_nonneg_left hmass (by positivity : (0 : ℝ) ≤ 24 * (ℓv * T ^ 2 / N))
  nlinarith

/-! ## Discrete baths whose levels are values of the band -/

section cells
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε : ℝ → ℝ → ℝ}

/-- **`exists_moving` with uniformly Lipschitz levels.** If `ε x v` is Lipschitz in time with a
    constant `ℓ_v` that does not depend on `x`, the approximating discrete baths have levels with
    the same constant. -/
theorem exists_moving' (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    {ℓx ℓv T : ℝ} (hT : 0 ≤ T) (hℓv : 0 ≤ ℓv)
    (hx : ∀ x y, ∀ v ∈ Set.Icc 0 T, |ε x v - ε y v| ≤ ℓx * |x - y|)
    (hv' : ∀ x v v', |ε x v - ε x v'| ≤ ℓv * |v - v'|) {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℕ) (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ), LevLip E ℓv ∧
      DApprox D E Γ ε β T η := by
  have hv : ∀ x v v', |ε x v - ε x v'| ≤ ℓv * (1 + |x|) * |v - v'| := fun x v v' => by
    refine (hv' x v v').trans ?_
    have := mul_nonneg (mul_nonneg hℓv (abs_nonneg x)) (abs_nonneg (v - v'))
    linarith [show ℓv * (1 + |x|) * |v - v'| = ℓv * |v - v'| + ℓv * |x| * |v - v'| by ring]
  set g : ℝ → Matrix (Fin m) (Fin m) ℂ := fun x => Γ x with hg
  set I : ℝ := ∫ x, ‖g x‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hℓx : 0 ≤ ℓx := by
    have := hx 1 0 0 ⟨le_rfl, hT⟩
    simp only [sub_zero, abs_one, mul_one] at this
    exact (abs_nonneg _).trans this
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∫ x in (Set.Ioc (-R) R)ᶜ, ‖g x‖ ≤ η / 4 := by
    have h1 : Filter.Tendsto (fun n : ℕ => ∫ x in Set.Ioc (-(n : ℝ)) n, ‖g x‖) Filter.atTop
        (nhds I) := by
      have := intervalIntegral_tendsto_integral hi.norm
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        (tendsto_natCast_atTop_atTop (R := ℝ))
      refine this.congr fun n => ?_
      rw [intervalIntegral.integral_of_le]; · rfl
      show -(n : ℝ) ≤ n
      linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) (η / 4) (by positivity)
    refine ⟨(N + 1 : ℕ), by positivity, ?_⟩
    have h3 := hN (N + 1) (by omega)
    have h4 := integral_add_compl (measurableSet_Ioc (a := -((N + 1 : ℕ) : ℝ)) (b := (N + 1 : ℕ)))
      hi.norm
    rw [Real.dist_eq] at h3
    have h5 := (abs_lt.mp h3).1
    linarith
  set κ : ℝ := η / (8 * (I + 1))
  have hκ : 0 < κ := by positivity
  set R' : ℝ := |ε 0 0| + ℓx * R
  have hR' : ∀ x ∈ Set.Icc (-R) R, ε x 0 ∈ Set.Icc (-R') R' := fun x hx' => by
    have a1 := hx x 0 0 ⟨le_rfl, hT⟩
    have a2 : |x| ≤ R := abs_le.mpr hx'
    have a3 : |ε x 0| ≤ R' := by
      calc |ε x 0| = |(ε x 0 - ε 0 0) + ε 0 0| := by ring_nf
        _ ≤ |ε x 0 - ε 0 0| + |ε 0 0| := abs_add_le _ _
        _ ≤ ℓx * |x - 0| + |ε 0 0| := by linarith
        _ ≤ R' := by rw [sub_zero]; nlinarith
    exact abs_le.mp a3
  obtain ⟨d0, hd0, hgu⟩ := gu_uniform β R' hκ
  set d : ℝ := min (d0 / (ℓx + 1)) (κ / ((ℓx + 1) * (2 * T + 1)))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / d)
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have : 0 < 2 * R / d := by positivity
      simp at hN; linarith
    · exact h
  set w : ℝ := 2 * R / N with hw
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hw0 : 0 < w := by positivity
  have hwd : w < d := by
    rw [hw, div_lt_iff₀ hNR]; rw [div_lt_iff₀ hd] at hN; linarith
  have hclose : ∀ u ∈ Set.Icc 0 β, ∀ s s', s ∈ Set.Icc 0 T → s' ∈ Set.Icc 0 T →
      ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R, |x - y| ≤ w →
        ‖FD ε β s s' u x - FD ε β s s' u y‖ ≤ 2 * κ := by
    intro u hu s s' hs hs' x hx' y hy hxy
    refine (FD_sub hx hv hs hs' hu.1 hu.2 x y).trans ?_
    have hxyd : |x - y| ≤ d := hxy.trans hwd.le
    have b1 : ‖gu β u (ε x 0) - gu β u (ε y 0)‖ ≤ κ := by
      refine hgu u hu _ (hR' x hx') _ (hR' y hy) ?_
      calc |ε x 0 - ε y 0| ≤ ℓx * |x - y| := hx x y 0 ⟨le_rfl, hT⟩
        _ ≤ ℓx * (d0 / (ℓx + 1)) := by
          gcongr; exact hxyd.trans (min_le_left _ _)
        _ < d0 := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    have b2 : ℓx * |x - y| * (s + s') ≤ κ := by
      have e1 : |x - y| ≤ κ / ((ℓx + 1) * (2 * T + 1)) := hxyd.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at e1
      have e2 : ℓx * (s + s') ≤ (ℓx + 1) * (2 * T + 1) := by nlinarith [hs.1, hs'.1, hs.2, hs'.2]
      calc ℓx * |x - y| * (s + s') = |x - y| * (ℓx * (s + s')) := by ring
        _ ≤ |x - y| * ((ℓx + 1) * (2 * T + 1)) := by gcongr
        _ ≤ κ := e1
    linarith
  let p : ℕ → ℝ := fun i => -R + i * w
  have hpmono : Monotone p := fun i j h => by
    show -R + i * w ≤ -R + j * w
    gcongr
  have hp0 : p 0 = -R := by simp [p]
  have hpN : p N = R := by show -R + N * (2 * R / N) = R; field_simp; ring
  have hstep : ∀ i, p (i + 1) = p i + w := fun i => by simp only [p]; push_cast; ring
  have hpR : ∀ i, i ≤ N → p i ∈ Set.Icc (-R) R := fun i hi' =>
    ⟨hp0 ▸ hpmono (Nat.zero_le i), hpN ▸ hpmono hi'⟩
  let A : ℕ → Set ℝ := fun i => Set.Ioc (p i) (p (i + 1))
  have hAm : ∀ i, MeasurableSet (A i) := fun _ => measurableSet_Ioc
  choose V hV using fun i => integral_factor (A := A i) hi.integrableOn hp
  refine ⟨N * m, cellModel (fun i => ε (p i) 0) V,
    fun v k => ε (p (finProdFinEquiv.symm k).1) v, fun k v v' => hv' _ v v', ?_⟩
  intro α α' s s' u hs' hss hsT hu huβ
  have hsa : s ∈ Set.Icc 0 T := ⟨hs'.trans hss, hsT⟩
  have hsa' : s' ∈ Set.Icc 0 T := ⟨hs', hss.trans hsT⟩
  have hc := continuous_FD hx hv hsa hsa' β u
  have hK : kerB (cellModel (N := N) (fun i => ε (p i) 0) V)
      (fun v k => ε (p (finProdFinEquiv.symm k).1) v) β α α' s s' u =
      (∑ i ∈ Finset.range N, FD ε β s s' u (p i) • ∫ x in A i, g x) α α' := by
    rw [kerB_cell]
    simp only [hV]
  have hFi : Integrable fun x => FD ε β s s' u x • g x := integrable_FD hc hi hu huβ
  have hsplit : ∀ f : ℝ → Matrix (Fin m) (Fin m) ℂ, Integrable f →
      ∫ x in Set.Ioc (-R) R, f x = ∑ i ∈ Finset.range N, ∫ x in A i, f x := by
    intro f hf
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := N) (f := f)
      (μ := volume) (fun k _ => hf.intervalIntegrable)
    rw [hp0, hpN, intervalIntegral.integral_of_le (by linarith)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le (hpmono (Nat.le_succ i))]
  have hsplitn : ∫ x in Set.Ioc (-R) R, ‖g x‖ = ∑ i ∈ Finset.range N, ∫ x in A i, ‖g x‖ := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := N)
      (f := fun x => ‖g x‖) (μ := volume) (fun k _ => hi.norm.intervalIntegrable)
    rw [hp0, hpN, intervalIntegral.integral_of_le (by linarith)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le (hpmono (Nat.le_succ i))]
  have hmain : ‖(∑ i ∈ Finset.range N, FD ε β s s' u (p i) • ∫ x in A i, g x) -
      ∫ x in Set.Ioc (-R) R, FD ε β s s' u x • g x‖ ≤ η / 4 := by
    rw [hsplit _ hFi, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hcell : ∀ i ∈ Finset.range N, ‖FD ε β s s' u (p i) • (∫ x in A i, g x) -
        ∫ x in A i, FD ε β s s' u x • g x‖ ≤ 2 * κ * ∫ x in A i, ‖g x‖ := by
      intro i hiN
      have hiN' : i + 1 ≤ N := Finset.mem_range.mp hiN
      rw [← integral_smul, ← integral_sub (hi.integrableOn.fun_smul _) hFi.integrableOn,
        ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hi.norm.integrableOn.const_mul _) ?_
      refine (ae_restrict_iff' (hAm i)).mpr (Filter.Eventually.of_forall fun x hx' => ?_)
      rw [← sub_smul, norm_smul]
      have b1 := hpR i (by omega)
      have b2 := hpR (i + 1) hiN'
      have b3 := hstep i
      have b4 : p i < x := hx'.1
      have b5 : x ≤ p (i + 1) := hx'.2
      gcongr
      refine hclose u ⟨hu, huβ⟩ s s' hsa hsa' _ b1 _ ⟨by linarith [b1.1], by linarith [b2.2]⟩ ?_
      rw [abs_le]; constructor <;> linarith
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum, ← hsplitn]
    have h1 : ∫ x in Set.Ioc (-R) R, ‖g x‖ ≤ I :=
      setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    calc _ ≤ 2 * κ * (I + 1) := by gcongr; linarith
      _ = η / 4 := by simp only [κ]; field_simp; ring
  have htail : ‖∫ x in (Set.Ioc (-R) R)ᶜ, FD ε β s s' u x • g x‖ ≤ η / 4 := by
    have : ‖∫ x in (Set.Ioc (-R) R)ᶜ, FD ε β s s' u x • g x‖ ≤
        ∫ x in (Set.Ioc (-R) R)ᶜ, ‖g x‖ := by
      refine norm_integral_le_of_norm_le hi.norm.integrableOn
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_FD_le hu huβ x)
    linarith
  have hfull : Rescaled.drivenFam Γ β u ε s s' = (∫ x in Set.Ioc (-R) R, FD ε β s s' u x • g x) +
      ∫ x in (Set.Ioc (-R) R)ᶜ, FD ε β s s' u x • g x :=
    (integral_add_compl measurableSet_Ioc hFi).symm
  rw [hK, ← Matrix.sub_apply]
  refine (norm_apply_le_l2_opNorm _ α α').trans ?_
  rw [hfull, ← sub_sub]
  calc _ ≤ η / 4 + η / 4 := norm_sub_le_of_le hmain htail
    _ ≤ η := by linarith

end cells

/-! ## Steps with frozen rates on several folds -/

section frozen
variable {P : ℕ} {I : Type*}

/-- The steps `l` (latest first) with the rates `F s` at the left end `s` of each step. -/
def fzA (F : ℝ → I → ℂ) : List (Folds.FStep m P) → List (AStep m I)
  | [] => []
  | s :: r => (s.toStep, F (Folds.tdur r)) :: fzA F r

lemma durA_fzA (F : ℝ → I → ℂ) : ∀ l : List (Folds.FStep m P), durA (fzA F l) = Folds.tdur l
  | [] => by simp [fzA, durA, Folds.tdur]
  | s :: r => by rw [fzA, durA_cons, durA_fzA F r]; simp [Folds.tdur]

lemma fzA_node (F : ℝ → ℂ → ℂ) (g : I → ℂ) (s : ℝ) (k : I) :
    ∀ l : List (Folds.FStep m P), phA (fzA (fun v k => F v (g k)) l) s k =
      phA (fzA (fun v (_ : Unit) => F v (g k)) l) s ()
  | [] => by simp [fzA, phA]
  | x :: r => by
    have ih := fzA_node F g s k r
    simp only [fzA, phA, Pi.add_apply, Pi.smul_apply, durA_fzA, ih]

/-- The rates of `fzA` follow `F` within `ℓ τ` if the steps are at most `τ` long. -/
lemma fzA_track {F : ℝ → I → ℂ} {i : I} {ℓ τ : ℝ} (hℓ : 0 ≤ ℓ)
    (hF : ∀ v v', ‖F v i - F v' i‖ ≤ ℓ * |v - v'|) :
    ∀ l : List (Folds.FStep m P), (∀ s ∈ l, s.t ≤ τ) → Tr i (fun v => F v i) (ℓ * τ) 0 (fzA F l)
  | [], _ => trivial
  | s :: r, h => by
    refine ⟨fun v hv => ?_, fzA_track hℓ hF r fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    rw [durA_fzA, zero_add] at hv
    obtain ⟨a, b⟩ := hv
    have hs := h s List.mem_cons_self
    refine (hF _ _).trans ?_
    rw [abs_of_nonpos (by linarith)]
    have : -(Folds.tdur r - v) ≤ τ := by
      have : (s.toStep.t : ℝ) = s.t := rfl
      linarith
    exact mul_le_mul_of_nonneg_left this hℓ

/-- The frozen phase on the steps `l` follows `∫₀ˢ F`. -/
lemma fzA_phase {F : ℝ → I → ℂ} {i : I} {ℓ τ : ℝ} (hℓ : 0 ≤ ℓ)
    (hF : ∀ v v', ‖F v i - F v' i‖ ≤ ℓ * |v - v'|) {l : List (Folds.FStep m P)}
    (hτ : ∀ s ∈ l, s.t ≤ τ) (hτ0 : 0 ≤ τ) {s : ℝ} (hs : 0 ≤ s) (hsl : s ≤ Folds.tdur l) :
    ‖phA (fzA F l) s i - ∫ v in (0 : ℝ)..s, F v i‖ ≤ ℓ * τ * s := by
  have hc : Continuous fun v => F v i :=
    (LipschitzWith.of_dist_le_mul (K := ℓ.toNNReal) fun v v' => by
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hℓ]; exact hF v v').continuous
  exact phA_track hc (by positivity) _ (fzA_track hℓ hF l hτ) s hs (by rw [durA_fzA]; exact hsl)

variable {J : Type*} [Fintype J] [LinearOrder J] {L : ℕ}

lemma frzD_w (D : DiscreteModel m L) (G' : Fam J m) (wf : ℝ → J → ℂ) (Ev : ℝ → Fin L → ℝ) :
    ∀ l : List (Folds.FStep m P),
      ((Folds.frzD D G' wf Ev l).map (·.toD)).map (fun x => (x.toStep, x.w)) = fzA wf l
  | [] => rfl
  | s :: r => by
    rw [Folds.frzD, List.map_cons, List.map_cons, frzD_w D G' wf Ev r]; rfl

lemma frzD_e (D : DiscreteModel m L) (G' : Fam J m) (wf : ℝ → J → ℂ) (Ev : ℝ → Fin L → ℝ) :
    ∀ l : List (Folds.FStep m P),
      ((Folds.frzD D G' wf Ev l).map (·.toD)).map (fun x => (x.toStep, fun p => (x.e p : ℂ))) =
        fzA (fun v p => (Ev v p : ℂ)) l
  | [] => rfl
  | s :: r => by
    rw [Folds.frzD, List.map_cons, List.map_cons, frzD_e D G' wf Ev r]; rfl

lemma frzD_cp (D : DiscreteModel m L) (G' : Fam J m) (wf : ℝ → J → ℂ) (Ev : ℝ → Fin L → ℝ) :
    ∀ l : List (Folds.FStep m P), ∀ d ∈ Folds.frzD D G' wf Ev l, d.cp = Folds.base D G'
  | [], _, h => by simp [Folds.frzD] at h
  | s :: r, d, h => by
    rw [Folds.frzD, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact frzD_cp D G' wf Ev r d h

end frozen

/-- The error of the frozen steps: rule `ε`, bath `η_D`, frozen phases `2 ℓ_v τ T` weighted by
    `12 M + b²`. -/
def floqErr (ε ηD M b ℓv τ T : ℝ) : ℝ := ε + ηD + (12 * M + b ^ 2) * (2 * (ℓv * τ * T))

section close
variable {P : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {εc : ℝ → ℂ → ℂ} {εbar : ℂ → ℂ}
  {ψ : ℝ → ℂ → ℂ} {S : Finset ℝ} {σ C r a t D : ℝ}

/-- **Discrete baths for the frozen steps of a driven band.** On steps of length at most `τ`, of
    total length at most `T ≤ t`, and for every `η_D ∈ (0, 1]`, a discrete bath approximates the
    continuous bath to `η_D` and its kernels on the frozen steps agree with those of the modes of
    the rule up to `floqErr ε η_D M b ℓ_v τ T`: this is the hypothesis of `floq_cost`. -/
theorem floq_close (B : Floquet.Band S σ C r a Γ (εc 0) εbar ψ t D) {q : List (ℂ × ℂ)} {ε : ℝ}
    (hq : ∀ p ∈ q, p.1 ∈ Floquet.band S σ ∧ D * |p.1.im| ≤ 1 / 2 ∧ (εbar p.1).im ≤ 0)
    (hqε : ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
      ‖(∫ k in (-Real.pi)..Real.pi, Floquet.kern Γ (εc 0) εbar ψ β u s s' k) -
        ruleSum q (Floquet.kern Γ (εc 0) εbar ψ β u s s')‖ ≤ ε)
    (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0)
    (hint : ∀ (z : ℂ) (s s' : ℝ),
      ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z)
    (hreal : ∀ v x : ℝ, (εc v x).im = 0) {ℓx ℓv : ℝ} (hℓv : 0 ≤ ℓv)
    (hx : ∀ x y : ℝ, ∀ v ∈ Set.Icc 0 t, |(εc v x).re - (εc v y).re| ≤ ℓx * |x - y|)
    (hlip : ∀ z : ℂ, (z ∈ Floquet.band S σ ∨ z.im = 0) → ∀ v v',
      ‖εc v z - εc v' z‖ ≤ ℓv * |v - v'|)
    (hβ : 0 ≤ β) {T τ : ℝ} (hTt : T ≤ t) (hτ0 : 0 ≤ τ) (hδ : 2 * (ℓv * τ * T) ≤ 1)
    {ηD : ℝ} (hηD : 0 < ηD) (hηD1 : ηD ≤ 1) (l : List (Folds.FStep m P))
    (hτ : ∀ s ∈ l, s.t ≤ τ) (hlT : Folds.tdur l ≤ T) :
    ∃ (L : ℕ) (Dd : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
      DApprox Dd Ev Γ (lev εc) β T ηD ∧
      Folds.GClose Dd β (Folds.floqFam Γ (εc 0) q)
        (floqErr ε ηD (mass Γ q) (Folds.bΓ Γ) ℓv τ T)
        (Folds.frzD Dd (Folds.floqFam Γ (εc 0) q) (fun v i => εc v (Folds.knode q i)) Ev l) := by
  have hT0 : 0 ≤ T := (List.sum_nonneg (by
    intro x hx; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact s.t_nonneg)).trans hlT
  have hlipR : ∀ x v v' : ℝ, |(εc v x).re - (εc v' x).re| ≤ ℓv * |v - v'| := fun x v v' => by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hlip x (Or.inr (Complex.ofReal_im x)) v v')
  obtain ⟨L, Dd, Ev, hLev, hDA⟩ := exists_moving' (β := β) hi hp hT0 hℓv
    (ε := lev εc) (fun x y v hv => hx x y v ⟨hv.1, hv.2.trans hTt⟩) hlipR hηD
  set G' := Folds.floqFam Γ (εc 0) q
  set wf : ℝ → Lex (Fin q.length × Fin m) → ℂ := fun v i => εc v (Folds.knode q i)
  set δ : ℝ := 2 * (ℓv * τ * T)
  refine ⟨L, Dd, Ev, hDA, Folds.GClose.of_levels Dd G' (frzD_cp Dd G' wf Ev l) ?_⟩
  set d := (Folds.frzD Dd G' wf Ev l).map (·.toD)
  intro s s' hs' hss hsd α α' u hu huβ
  have hsl : s ≤ Folds.tdur l := by
    have : dur d = Folds.durG (Folds.frzD Dd G' wf Ev l) := rfl
    rw [this, Folds.durG_frzD] at hsd; exact hsd
  have hsT : s ≤ T := hsl.trans hlT
  have hst : s ≤ t := hsT.trans hTt
  have hb := v_leC hi hβ hT0 hDA hηD1
  -- the modes
  have hW : phW d s - phW d s' = fun k =>
      phA (fzA (fun v (_ : Unit) => εc v (Folds.knode q k)) l) s () -
        phA (fzA (fun v (_ : Unit) => εc v (Folds.knode q k)) l) s' () := by
    funext k
    simp only [phW, Pi.sub_apply]
    rw [phase_eq_phA, phase_eq_phA, frzD_w, fzA_node εc (Folds.knode q) s k l,
      fzA_node εc (Folds.knode q) s' k l]
  have k1 : ‖G'.KD β α α' (phW d s - phW d s') u - Rescaled.drivenFam Γ β u (lev εc) s s' α α'‖
      ≤ ε + 12 * δ * mass Γ q := by
    rw [hW, floqFam_KD' (φ := fun z => phA (fzA (fun v (_ : Unit) => εc v z) l) s () -
      phA (fzA (fun v (_ : Unit) => εc v z) l) s' ()), ← Matrix.sub_apply]
    refine (norm_apply_le_l2_opNorm _ α α').trans ?_
    refine rule_phase B hq hqε hsupp hreal hlipR hint hs' hss hst hu huβ hδ fun p hp => ?_
    have hL := hlip p.1 (Or.inl (hq p hp).1)
    have t1 := fzA_phase (F := fun v (_ : Unit) => εc v p.1) (i := ()) hℓv hL hτ hτ0
      (hs'.trans hss) hsl
    have t2 := fzA_phase (F := fun v (_ : Unit) => εc v p.1) (i := ()) hℓv hL hτ hτ0 hs'
      (hss.trans hsl)
    rw [hint p.1 s 0] at t1
    rw [hint p.1 s' 0] at t2

    rw [show ∀ a b c d e : ℂ, a - b - (c - d) = (a - (c - e)) - (b - (d - e)) by
      intros; ring]
    refine (norm_sub_le_of_le t1 t2).trans ?_
    simp only [δ]
    nlinarith [mul_nonneg hℓv hτ0]
  -- the bath
  set θ : Fin L → ℂ := fun p => ((Rescaled.prim (fun v => Ev v p) s -
    Rescaled.prim (fun v => Ev v p) s' : ℝ) : ℂ)
  have hθ : ∀ p, ‖θ p - (phE d s - phE d s') p‖ ≤ δ := by
    intro p
    have hL : ∀ v v', ‖(fun v p => (Ev v p : ℂ)) v p - (fun v p => (Ev v p : ℂ)) v' p‖ ≤
        ℓv * |v - v'| := fun v v' => by
      simp only
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hLev p v v'
    have t1 := fzA_phase (F := fun v p => (Ev v p : ℂ)) (i := p) hℓv hL hτ hτ0 (hs'.trans hss)
      hsl
    have t2 := fzA_phase (F := fun v p => (Ev v p : ℂ)) (i := p) hℓv hL hτ hτ0 hs'
      (hss.trans hsl)

    rw [prim_eq] at t1 t2
    have e : θ p - (phE d s - phE d s') p =
        -((phA (fzA (fun v p => (Ev v p : ℂ)) l) s p -
          ((Rescaled.prim (fun v => Ev v p) s : ℝ) : ℂ)) -
        (phA (fzA (fun v p => (Ev v p : ℂ)) l) s' p -
          ((Rescaled.prim (fun v => Ev v p) s' : ℝ) : ℂ))) := by
      simp only [phE, θ, Pi.sub_apply]
      rw [phase_eq_phA, phase_eq_phA, frzD_e]; push_cast; ring
    rw [e, norm_neg]
    refine (norm_sub_le_of_le t1 t2).trans ?_
    simp only [δ]
    nlinarith [mul_nonneg hℓv hτ0]
  have hr1 : ∀ p, ((phE d s - phE d s') p).im = 0 := fun p => by
    have a1 := phase_im (fun x p => (x.e p : ℂ)) p d (fun x _ => by simp) s
    have a2 := phase_im (fun x p => (x.e p : ℂ)) p d (fun x _ => by simp) s'
    simp only [Pi.sub_apply, Complex.sub_im, phE, a1, a2, sub_zero]
  have hr2 : ∀ p, (θ p).im = 0 := fun p => Complex.ofReal_im _
  have hv0 : 0 ≤ Dd.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hδ0 : 0 ≤ δ := by positivity
  have k2 := KD_phys_sub Dd hu huβ α α' hδ0 hr2 hr1 hθ
  have k3 : Dd.v ^ 2 * δ ≤ Folds.bΓ Γ ^ 2 * δ := by gcongr
  have k4 := hDA α α' s s' u hs' hss hsT hu huβ
  rw [norm_sub_rev] at k4
  rw [show kerB Dd Ev β α α' s s' u = (physFam Dd).KD β α α' θ u from rfl] at k4
  have t1 := norm_sub_le_norm_sub_add_norm_sub (G'.KD β α α' (phW d s - phW d s') u)
    (Rescaled.drivenFam Γ β u (lev εc) s s' α α') ((physFam Dd).KD β α α' (phE d s - phE d s') u)
  have t2 := norm_sub_le_norm_sub_add_norm_sub (Rescaled.drivenFam Γ β u (lev εc) s s' α α')
    ((physFam Dd).KD β α α' θ u) ((physFam Dd).KD β α α' (phE d s - phE d s') u)
  have e : floqErr ε ηD (mass Γ q) (Folds.bΓ Γ) ℓv τ T =
      ε + ηD + (12 * mass Γ q + Folds.bΓ Γ ^ 2) * δ := rfl
  rw [e]
  rw [norm_sub_rev] at k2
  linarith [k2.trans k3]

end close

/-! ## The number of operations against continuous baths -/

section cost
universe u

/-- **Proposition 3(c), the number of operations, without hypothesis on the bath.** As
    `Folds.floquet_cost` for a band `ε_k(v)` that satisfies the hypotheses of `floquet_moving`,
    with frequencies `ε_{k_i}(s_j)` frozen at the left ends of steps of length at most `τ`: the
    discrete baths required there exist. For every `η_D ∈ (0, 1]` and every `ω` a discrete bath
    approximates the continuous bath to `η_D` and the program computes its correlator on the steps
    up to `δ + 4 η W²`, `η = ε + η_D + (12 K log (1/ε) + b²) · 2 ℓ_v τ T`. -/
theorem floquet_cost_moving {m : ℕ} {S : Finset ℝ} (hπ : Real.pi ∈ S) (hπ' : -Real.pi ∈ S)
    (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (εc : ℝ → ℂ → ℂ) (εbar : ℂ → ℂ)
      (ψ : ℝ → ℂ → ℂ) (t D E ℓx ℓv : ℝ), 0 ≤ D → 0 ≤ E → 0 ≤ ℓv →
      Floquet.Band S σ C r a Γ (εc 0) εbar ψ t D →
      Integrable (fun x : ℝ => Γ x) → (∀ x : ℝ, (Γ x).PosSemidef) →
      (∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0) →
      (∀ (z : ℂ) (s s' : ℝ),
        ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z) →
      (∀ v x : ℝ, (εc v x).im = 0) →
      (∀ x y : ℝ, ∀ v ∈ Set.Icc 0 t, |(εc v x).re - (εc v y).re| ≤ ℓx * |x - y|) →
      (∀ z : ℂ, (z ∈ Floquet.band S σ ∨ z.im = 0) → ∀ v v',
        ‖εc v z - εc v' z‖ ≤ ℓv * |v - v'|) →
      (∀ v, ∀ z ∈ Floquet.band S σ, ‖εc v z‖ ≤ E) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * (1 + D) * Real.log (1 / ε) ^ 2 ∧
        ∀ (Ω : Type u) (P : ℕ) (β T τ δ B ηD : ℝ) (h₀ : Ω → IOp m)
          (l : List (Ω → Folds.FStep m P)), 0 < β → 0 ≤ T → T ≤ t → 0 ≤ τ → 0 < δ →
          δ < 1 / 2 → 0 ≤ B → 0 < ηD → ηD ≤ 1 → Folds.Admissible T B h₀ l →
          (∀ s ∈ l, ∀ ω, (s ω).t ≤ τ) → 2 * (ℓv * τ * T) ≤ 1 →
          floqErr ε ηD (K * Real.log (1 / ε)) (Folds.bΓ Γ) ℓv τ T *
            (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4 →
          ∃ (z : Ω → ℂ) (k : ℕ), Arith.Computes (Folds.inputsQ Γ (εc 0) q β h₀
              (fun _ v i => εc v (Folds.knode q i)) l) {z} k ∧
            (k : ℝ) ≤ ((4 : ℝ) ^ ((P + 1) * (m + q.length * m))) ^ 3 * ((l.length + 2) *
              (463 + 32 * (Folds.gQ m P q.length B E (K * Real.log (1 / ε)) * (T + β) + 2) *
                (l.length + 2 * (Folds.gQ m P q.length B E (K * Real.log (1 / ε)) * (T + β)) +
                  (1 + β * B) + Real.log (1 / δ) + 12))) ∧
            ∀ ω, ∃ (L : ℕ) (Dd : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
              DApprox Dd Ev Γ (lev εc) β T ηD ∧
              ‖z ω - Folds.corrG Dd β (h₀ ω) (Folds.frzD Dd (Folds.floqFam Γ (εc 0) q)
                (fun v i => εc v (Folds.knode q i)) Ev (l.map (· ω)))‖ ≤
                δ + 4 * (floqErr ε ηD (K * Real.log (1 / ε)) (Folds.bΓ Γ) ℓv τ T *
                  (4 * m * (P + 1) * (T + β)) ^ 2) := by
  obtain ⟨K, hK, hQ⟩ := Floquet.quadrature_nodes
    (E := Matrix (Fin m) (Fin m) ℂ) hπ hπ' hS hσ hσ1 hC hr ha
  refine ⟨K, hK, fun Γ εc εbar ψ t D E ℓx ℓv hD hE hℓv Bd hi hp hsupp hint hreal hx hlip hEb ε hε
    hε2 => ?_⟩
  obtain ⟨q, hlen, hnodes, hmass, hqε⟩ := hQ Γ (εc 0) εbar ψ t D hD Bd ε hε hε2
  have hqε' := fun β u s s' a1 a2 a3 a4 a5 => (hqε β u s s' a1 a2 a3 a4 a5).2
  refine ⟨q, hlen, fun Ω P β T τ δ B ηD h₀ l hβ hT hTt hτ hδ hδ2 hB hηD hηD1 H hτl hsm hsmall =>
    ?_⟩
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set W : ℝ := 4 * m * (P + 1) * (T + β)
  set η := floqErr ε ηD (mass Γ q) (Folds.bΓ Γ) ℓv τ T
  have hm0 : 0 ≤ mass Γ q := List.sum_nonneg (by
    intro x hx; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hηle : η ≤ floqErr ε ηD (K * Real.log (1 / ε)) (Folds.bΓ Γ) ℓv τ T := by
    simp only [η, floqErr]
    have : 0 ≤ 2 * (ℓv * τ * T) := by positivity
    nlinarith
  have hη0 : 0 ≤ η := by
    simp only [η, floqErr]; positivity
  have hW2 : 0 ≤ W ^ 2 := sq_nonneg _
  have hnode : ∀ p ∈ q, |(εc 0 p.1).im| ≤ |(εc 0 p.1).re| ∧ ‖εc 0 p.1‖ ≤ E := fun p hp =>
    ⟨Bd.sect _ (hnodes p hp).1, hEb 0 _ (hnodes p hp).1⟩
  have hclose : ∀ ω, ∃ (L : ℕ) (Dd : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
      DApprox Dd Ev Γ (lev εc) β T ηD ∧ Folds.GClose Dd β (Folds.floqFam Γ (εc 0) q) η
        (Folds.frzD Dd (Folds.floqFam Γ (εc 0) q) (fun v i => εc v (Folds.knode q i)) Ev
          (l.map (· ω))) := fun ω => by
    refine floq_close Bd hnodes hqε' hi hp hsupp hint hreal hℓv hx hlip hβ.le hTt hτ hsm hηD hηD1
      (l.map (· ω)) (fun s hs => ?_) ?_
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs; exact hτl g hg ω
    · simpa [Folds.tdur, List.map_map, Function.comp_def] using H.time ω
  obtain ⟨z, k, c1, c2, c3⟩ := Folds.floq_cost (Ω := Ω) (h₀ := h₀) (l := l)
    (wf := fun _ v i => εc v (Folds.knode q i)) hβ hT hδ hδ2 hB hE (mul_nonneg hK.le hL) hnode
    hmass H (fun ω v i => hEb v _ (hnodes _ (Folds.node_mem (ofLex i).1)).1) hη0
    (le_trans (mul_le_mul_of_nonneg_right hηle hW2) hsmall)
    (fun ω => by obtain ⟨L, Dd, Ev, -, h⟩ := hclose ω; exact ⟨L, Dd, Ev, h⟩)
  refine ⟨z, k, c1, c2, fun ω => ?_⟩
  obtain ⟨L, Dd, Ev, h1, h2⟩ := hclose ω
  refine ⟨L, Dd, Ev, h1, (c3 ω Dd Ev h2).trans ?_⟩
  have := mul_le_mul_of_nonneg_right hηle hW2
  linarith

end cost

/-! ## The Peierls band -/

section peierls
open Floquet.Peierls

lemma eps_real (A Ω v x : ℝ) : eps A Ω v x = ((-2 * Real.cos (x - ph A Ω v) : ℝ) : ℂ) := by
  rw [eps]; push_cast; ring

/-- The Peierls band is Lipschitz in time with constant `8 |A| Ω` for `|Im k| ≤ 1`. -/
lemma eps_lip {A Ω : ℝ} (hΩ : 0 < Ω) {z : ℂ} (hz : |z.im| ≤ 1) (v v' : ℝ) :
    ‖eps A Ω v z - eps A Ω v' z‖ ≤ 8 * |A| * Ω * |v - v'| := by
  set p := ph A Ω v with hp
  set p' := ph A Ω v' with hp'
  have e : eps A Ω v z - eps A Ω v' z =
      4 * Complex.sin ((z - p + (z - p')) / 2) * Complex.sin (((p' - p) / 2 : ℝ) : ℂ) := by
    simp only [eps]
    rw [← hp, ← hp', ← mul_sub, Complex.cos_sub_cos]; push_cast; ring_nf
  have h1 : ‖Complex.sin ((z - p + (z - p')) / 2)‖ ≤ 4 := by
    refine norm_sin_le ?_
    have : ((z - p + (z - p')) / 2).im = z.im := by simp
    rw [this]; exact hz
  have h2 : ‖Complex.sin (((p' - p) / 2 : ℝ) : ℂ)‖ ≤ |p - p'| / 2 := by
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_div, abs_two, abs_sub_comm]
  have h3 : |p - p'| ≤ |A| * Ω * |v - v'| := by
    simp only [p, p', ph]
    rw [← mul_sub, abs_mul, mul_assoc]
    gcongr
    refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_pos hΩ]
  rw [e, norm_mul, norm_mul, Complex.norm_ofNat]
  calc _ ≤ 4 * 4 * (|p - p'| / 2) := by gcongr
    _ ≤ 4 * 4 * (|A| * Ω * |v - v'| / 2) := by gcongr
    _ = _ := by ring

/-- **Proposition 3(c) for the Peierls band in the continuum.** Let `Γ` vanish off `[-π, π]`
    and satisfy Definition 1 on the sectors over `(-π, π) ∖ S` with opening `σ ≤ 1/4`. One rule
    with `K (1 + 1/Ω) log² (1/ε)` complex momenta and the rates `-2 cos(k_j - A sin Ωv)` frozen on
    `N` steps per leg gives the correlator of the continuous bath with levels
    `-2 cos(x - A sin Ωv)` up to `4 η W² + 2 ℓ (1 + b) T² / N`, `W = 4 m (T + β)`, for
    `η ≥ ε + 24 K log (1/ε) · 8 |A| Ω T² / N`. `K` does not depend on `A`, `Ω`, `t` or `β`. -/
theorem peierls_moving {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S) (h1 : Real.pi / 2 ∈ S)
    (h1' : -(Real.pi / 2) ∈ S) (hπ : Real.pi ∈ S) (hπ' : -Real.pi ∈ S)
    (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ Γ : ℂ → Matrix (Fin m) (Fin m) ℂ,
      DifferentiableOn ℂ Γ (Floquet.band S σ) →
      (∀ z ∈ Floquet.band S σ, dS S z.re ≤ 1 → ‖Γ z‖ ≤ C * dS S z.re ^ (r - 1)) →
      (∀ z ∈ Floquet.band S σ, 1 ≤ dS S z.re → ‖Γ z‖ ≤ C * dS S z.re ^ (-1 - a)) →
      Integrable (fun x : ℝ => Γ x) → (∀ x : ℝ, (Γ x).PosSemidef) →
      (∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0) →
      ∀ A Ω t : ℝ, 0 < Ω → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * (1 + 1 / Ω) * Real.log (1 / ε) ^ 2 ∧
        ∀ (β T ℓ : ℝ) (h₀ : IOp m) (l : List (Leg m)) (c : ℂ), 0 < β → T ≤ t →
        pp m * h₀ = h₀ * pp m → h₀.IsHermitian → 0 ≤ ℓ → (∀ g ∈ l, g.Good ℓ) → durL l ≤ T →
        IsDrivenCorrC Γ (lev (eps A Ω)) β T h₀ l c →
        ∀ (N : ℕ) (η : ℝ), N ≠ 0 → 2 * (8 * |A| * Ω * T ^ 2 / N) ≤ 1 →
        ε + 24 * K * Real.log (1 / ε) * (8 * |A| * Ω * T ^ 2 / N) ≤ η →
        η * (4 * m * (T + β)) ^ 2 < 1 / 4 →
        auxValD (Folds.floqFam Γ (eps A Ω 0) q) β h₀ [] ≠ 0 ∧
          ‖auxCorrD (Folds.floqFam Γ (eps A Ω 0) q) β h₀ (coarse N (floqW q (eps A Ω)) l) - c‖ ≤
            4 * (η * (4 * m * (T + β)) ^ 2) + 2 * (ℓ * (1 + Folds.bΓ Γ) * T ^ 2 / N) := by
  have hpi := Real.pi_pos
  obtain ⟨K0, hK0, hF⟩ := floquet_moving (m := m) hπ hπ' hS hσ (by linarith) hC hr ha
  refine ⟨K0 * (1 + 48 * Real.pi), by positivity,
    fun Γ hΓ hn hf hi hp hsupp A Ω t hΩ ε hε hε2 => ?_⟩
  have hℓv : 0 ≤ 8 * |A| * Ω := by positivity
  obtain ⟨q, hlen, hq⟩ := hF Γ (eps A Ω) (ebar A Ω) (psi A Ω) t (48 * Real.pi / Ω) 2
    (8 * |A| * Ω) (by positivity) hℓv (band_peierls h0 h1 h1' hσ hσ4 hΓ hn hf hΩ t) hi hp hsupp
    (fun z s s' => int_eps z s s') (fun v x => by rw [eps_real]; exact Complex.ofReal_im _)
    (fun x y v _ => by
      rw [eps_real, eps_real, Complex.ofReal_re, Complex.ofReal_re,
        show -2 * Real.cos (x - ph A Ω v) - -2 * Real.cos (y - ph A Ω v) =
          2 * (Real.cos (y - ph A Ω v) - Real.cos (x - ph A Ω v)) by ring, abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans_eq ?_) zero_le_two
      rw [abs_sub_comm]; ring_nf)
    (fun z hz v v' => eps_lip hΩ (hz.elim (fun h => band_im h0 hσ4 h)
      (fun h => by rw [h, abs_zero]; exact zero_le_one)) v v') ε hε hε2
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  refine ⟨q, ?_, fun β T ℓ h₀ l c hβ hTt H hh hℓ hl hlT hc N η hN hδ hη hs =>
    hq β T ℓ h₀ l c hβ hTt H hh hℓ hl hlT hc N η hN hδ (le_trans ?_ hη) hs⟩
  · have hD : 1 + 48 * Real.pi / Ω ≤ (1 + 48 * Real.pi) * (1 + 1 / Ω) := by
      have e : 48 * Real.pi / Ω = 48 * Real.pi * (1 / Ω) := by ring
      have : 0 ≤ 1 / Ω := by positivity
      rw [e]; nlinarith
    calc (q.length : ℝ) ≤ K0 * (1 + 48 * Real.pi / Ω) * Real.log (1 / ε) ^ 2 := hlen
      _ ≤ K0 * ((1 + 48 * Real.pi) * (1 + 1 / Ω)) * Real.log (1 / ε) ^ 2 := by gcongr
      _ = _ := by ring
  · have : 0 ≤ 8 * |A| * Ω * T ^ 2 / N := by positivity
    have : 0 ≤ 24 * K0 * Real.log (1 / ε) * (8 * |A| * Ω * T ^ 2 / N) := by positivity
    nlinarith

end peierls

end ImpurityComplexity.Exchange
