import ImpurityComplexity.ThermalCorrelator
import ImpurityComplexity.ContourStability

/-!
# Stability of thermal correlators on a discretized contour

`contour_stability` takes the expansion in `δK` and the bound on its coefficients as hypotheses.
Here both are derived. A contour is a list of slices `(u, V)`: imaginary time `u ≥ 0` followed by a
real-time propagator `V`. Without insertions its slices multiply to `e^{-βH}`. The perturbed
functional is the contour-ordered trace of `X exp(∑ δK(a,b) d†(a) d(b))`, written out as its power
series in fermionically ordered products. Its coefficients are thermal correlators of the exact
dynamics, so `thermal_correlator_le` bounds them.
-/

namespace ImpurityComplexity

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_one_matrix_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
  simp only [conjTranspose_one, mul_one] at h
  nlinarith [norm_nonneg (1 : Matrix n n ℂ)]

/-- Unitary propagators are contractions. -/
lemma norm_le_one_of_unitary {U : Matrix n n ℂ} (h : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [h] at h2
  nlinarith [norm_nonneg U, norm_one_matrix_le (n := n)]

/-- An operator inserted at slice `site`; `odd` marks fermionic operators. -/
structure Insertion (N : ℕ) (n : Type*) where
  site : Fin N
  op : Matrix n n ℂ
  odd : Bool

namespace Insertion

variable {N : ℕ}

/-- Number of odd pairs that contour ordering exchanges. -/
def inversions : List (Insertion N n) → ℕ
  | [] => 0
  | x :: s => (s.filter fun y => x.odd && y.odd && decide (y.site < x.site)).length + inversions s

/-- Product of the operators inserted at slice `a`, in their given order. -/
noncomputable def at_ (s : List (Insertion N n)) (a : Fin N) : Matrix n n ℂ :=
  ((s.filter fun x => decide (x.site = a)).map op).prod

lemma norm_at_le {s : List (Insertion N n)} (hs : ∀ x ∈ s, ‖x.op‖ ≤ 1) (a : Fin N) :
    ‖at_ s a‖ ≤ 1 := by
  unfold at_
  have h : ∀ x ∈ s.filter fun x => decide (x.site = a), ‖x.op‖ ≤ 1 :=
    fun x hx => hs x (List.mem_of_mem_filter hx)
  generalize s.filter (fun x => decide (x.site = a)) = t at h
  induction t with
  | nil => simpa using norm_one_matrix_le
  | cons x t ih =>
    rw [List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_one_real (h x (by simp)) (norm_nonneg _)
      (ih fun y hy => h y (by simp [hy])))

end Insertion

/-- Contour-ordered trace of the insertions `s`, with the fermionic sign of the ordering. -/
noncomputable def ordered (H : Matrix n n ℂ) (l : List (ℝ × Matrix n n ℂ))
    (s : List (Insertion l.length n)) : ℂ :=
  (-1) ^ Insertion.inversions s *
    (word H (List.ofFn fun a => ((l.get a).1, (l.get a).2 * Insertion.at_ s a))).trace

/-- A discretized contour for the thermal state `e^{-βH}`. -/
structure IsContour (H : Matrix n n ℂ) (β : ℝ) (l : List (ℝ × Matrix n n ℂ)) : Prop where
  ne_nil : l ≠ []
  slice : ∀ p ∈ l, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1
  length : (l.map Prod.fst).sum = β
  closed : word H l = heat H β

lemma ordered_nil {H : Matrix n n ℂ} {β : ℝ} {l : List (ℝ × Matrix n n ℂ)}
    (hl : IsContour H β l) : ordered H l [] = (heat H (β : ℂ)).trace := by
  have : (List.ofFn fun a : Fin l.length => ((l.get a).1, (l.get a).2 * Insertion.at_ [] a)) = l := by
    simp [Insertion.at_, List.ofFn_get]
  rw [ordered, this, hl.closed]; simp [Insertion.inversions]

/-- Every contour-ordered correlator of contractions is bounded by the partition function. -/
lemma norm_ordered_le {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ}
    {l : List (ℝ × Matrix n n ℂ)} (hl : IsContour H β l) {s : List (Insertion l.length n)}
    (hs : ∀ x ∈ s, ‖x.op‖ ≤ 1) : ‖ordered H l s‖ ≤ (heat H (β : ℂ)).trace.re := by
  have h := thermal_correlator_le H hH
    (List.ofFn fun a => ((l.get a).1, (l.get a).2 * Insertion.at_ s a))
    (by
      have := hl.ne_nil
      intro h; apply this
      have := congrArg List.length h
      simpa using this)
    (by
      intro p hp
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨h1, h2⟩ := hl.slice (l.get a) (List.get_mem _ _)
      exact ⟨h1, (norm_mul_le _ _).trans
        (mul_le_one_real h2 (norm_nonneg _) (Insertion.norm_at_le hs a))⟩)
    1 norm_one_matrix_le
  have e : ((List.ofFn fun a => ((l.get a).1, (l.get a).2 * Insertion.at_ s a)).map Prod.fst).sum
      = β := by
    rw [← hl.length, List.map_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [e, mul_one] at h
  rw [ordered, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact h

/-- The partition function is real and positive. -/
lemma partition_pos [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) :
    0 < (heat H (β : ℂ)).trace.re ∧ (heat H (β : ℂ)).trace = ((heat H (β : ℂ)).trace.re : ℂ) := by
  have key : ∀ C : Matrix n n ℂ, ‖C‖ ≤ 1 →
      ‖(heat H (β : ℂ) * C).trace‖ ≤ (heat H (β : ℂ)).trace.re := fun C hC => by
    simpa [word] using thermal_correlator_le H hH [(β, 1)] (by simp)
      (by
        intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨hβ, norm_one_matrix_le⟩) C hC
  have h1 := key 1 norm_one_matrix_le
  rw [mul_one] at h1
  have h0 : 0 ≤ (heat H (β : ℂ)).trace.re := (norm_nonneg _).trans h1
  have him : (heat H (β : ℂ)).trace.im = 0 := by
    have h2 := Complex.sq_norm_sub_sq_re (heat H (β : ℂ)).trace
    nlinarith [norm_nonneg (heat H (β : ℂ)).trace, sq_nonneg (heat H (β : ℂ)).trace.im]
  refine ⟨h0.lt_of_ne' fun h => ?_, Complex.ext (by simp) (by simpa using him)⟩
  -- otherwise `Tr(e^{-βH} C) = 0` for all contractions `C`, hence `e^{-βH} = 0`
  set M := heat H (β : ℂ) with hM
  have hMu : M * heat H (-(β : ℂ)) = 1 := by rw [hM, ← heat_add, add_neg_cancel, heat_zero]
  have hM0 : M ≠ 0 := by
    intro h; rw [h, zero_mul] at hMu; exact zero_ne_one hMu
  have hn : 0 < ‖M‖ := norm_pos_iff.mpr hM0
  have h3 := key (((‖M‖⁻¹ : ℝ) : ℂ) • Mᴴ) (by
    rw [norm_smul, Matrix.l2_opNorm_conjTranspose, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne'])
  rw [h, norm_le_zero_iff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact hn.ne' (by simpa using h3)
  · refine hM0 (Matrix.ext fun i j => ?_)
    have h4 : ∑ i, ∑ j, ‖M i j‖ ^ 2 = 0 := by
      have h5 := congrArg Complex.re h3
      simpa [Matrix.trace, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_pow] using h5
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg ‖M i j‖).mp h4 i (Finset.mem_univ _)
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖M i j‖).mp h6 j
      (Finset.mem_univ _)
    simpa using h7

variable {P : Type*} [Fintype P]

/-- Insertions of the bilinears `d†(a) d(b)` for the pairs `p`. -/
def bilinears {N k : ℕ} (dag ann : P → Insertion N n) (p : Fin k → P × P) :
    List (Insertion N n) :=
  (List.ofFn p).flatMap fun q => [dag q.1, ann q.2]

/-- Contour-ordered trace of `X exp(∑ δK(a,b) d†(a) d(b))`. -/
noncomputable def perturbed (H : Matrix n n ℂ) (l : List (ℝ × Matrix n n ℂ))
    (dag ann : P → Insertion l.length n) (δK : P × P → ℂ) (X : List (Insertion l.length n)) : ℂ :=
  ∑' k, taylorTerm δK (fun _ p => ordered H l (X ++ bilinears dag ann p)) k

/-- **Contour stability for the thermal state.** No expansion or bound is assumed: for Hermitian
    `H`, any contour, and any contractions, a kernel perturbation with `‖δK‖_ℓ¹ ≤ 1/4` moves every
    normalized contour-ordered correlator by at most `4 ‖δK‖_ℓ¹`. -/
theorem thermal_contour_stability [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ}
    {l : List (ℝ × Matrix n n ℂ)} (hl : IsContour H β l) (dag ann : P → Insertion l.length n)
    (hdag : ∀ a, ‖(dag a).op‖ ≤ 1) (hann : ∀ a, ‖(ann a).op‖ ≤ 1)
    (X : List (Insertion l.length n)) (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    (δK : P × P → ℂ) (hδ : ∑ q, ‖δK q‖ ≤ (1 : ℝ) / 4) :
    perturbed H l dag ann δK [] ≠ 0 ∧
      ‖perturbed H l dag ann δK X / perturbed H l dag ann δK [] - ordered H l X / ordered H l []‖
        ≤ 4 * ∑ q, ‖δK q‖ := by
  have hβ : 0 ≤ β := by
    rw [← hl.length]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hl.slice p hp).1
  obtain ⟨hZ, hZr⟩ := partition_pos hH hβ
  set Z := (heat H (β : ℂ)).trace.re with hZdef
  have hZ0 : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hnil : ordered H l [] = Z := by rw [ordered_nil hl, hZr]
  -- all coefficients are thermal correlators
  have hc : ∀ Y : List (Insertion l.length n), (∀ x ∈ Y, ‖x.op‖ ≤ 1) → ∀ k (p : Fin k → P × P),
      ‖ordered H l (Y ++ bilinears dag ann p) / (Z : ℂ)‖ ≤ 1 := by
    intro Y hY k p
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_one hZ]
    refine norm_ordered_le hH hl fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact hY x hx
    · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hx
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hdag _
      · rw [List.mem_singleton.mp hq]; exact hann _
  -- the perturbed functional is its expansion around the exact point
  have hexp : ∀ Y : List (Insertion l.length n), (∀ x ∈ Y, ‖x.op‖ ≤ 1) →
      perturbed H l dag ann δK Y = ordered H l Y + Z * ∑' k,
        taylorTerm δK (fun _ p => ordered H l (Y ++ bilinears dag ann p) / (Z : ℂ)) (k + 1) := by
    intro Y hY
    have e : ∀ k, taylorTerm δK (fun _ p => ordered H l (Y ++ bilinears dag ann p)) k = Z *
        taylorTerm δK (fun _ p => ordered H l (Y ++ bilinears dag ann p) / (Z : ℂ)) k := by
      intro k
      simp only [taylorTerm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp
    have hs := (taylor_series_bound δK
      (fun _ p => ordered H l (Y ++ bilinears dag ann p) / (Z : ℂ)) (hc Y hY)).1
    have hs' := (summable_nat_add_iff 1).mp hs
    rw [perturbed, tsum_congr e, tsum_mul_left, hs'.tsum_eq_zero_add, mul_add]
    congr 1
    simp only [taylorTerm, bilinears]
    simp
    field_simp
  have h := contour_stability (N_tilde := perturbed H l dag ann δK X)
    (Z_tilde := perturbed H l dag ann δK []) δK
    (fun _ p => ordered H l (X ++ bilinears dag ann p) / (Z : ℂ))
    (fun _ p => ordered H l ([] ++ bilinears dag ann p) / (Z : ℂ))
    (hc X hX) (hc [] (by simp)) (N := ordered H l X) hZ
    (by simpa [bilinears] using hc X hX 0 Fin.elim0) (hexp X hX)
    (by rw [hexp [] (by simp), hnil]) hδ
  rw [hnil]; exact h

/-- The Kadanoff–Baym contour: the backward branch, the forward branch with (possibly driven)
    propagators `Us`, and the imaginary leg cut into pieces `τs`. Latest slices stand first. -/
def kadanoffBaym (Us : List (Matrix n n ℂ)) (τs : List ℝ) : List (ℝ × Matrix n n ℂ) :=
  (Us.map fun U => (0, Uᴴ)) ++ (Us.reverse.map fun U => (0, U)) ++ τs.map fun τ => (τ, 1)

/-- It is a contour for every choice of unitary propagators. -/
theorem kadanoffBaym_isContour (H : Matrix n n ℂ) {Us : List (Matrix n n ℂ)}
    (hU : ∀ U ∈ Us, Uᴴ * U = 1) {τs : List ℝ} (hτ : ∀ τ ∈ τs, 0 ≤ τ) (h0 : τs ≠ []) :
    IsContour H τs.sum (kadanoffBaym Us τs) := by
  have hreal : ∀ Us : List (Matrix n n ℂ), (∀ U ∈ Us, Uᴴ * U = 1) →
      (Us.map conjTranspose).prod * Us.reverse.prod = 1 := by
    intro Us h
    induction Us with
    | nil => simp
    | cons U t ih =>
      have := ih fun V hV => h V (by simp [hV])
      rw [List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        Matrix.mul_assoc, ← Matrix.mul_assoc _ _ U, this, Matrix.one_mul, h U (by simp)]
  have himag : ∀ τs : List ℝ, word H (τs.map fun τ => (τ, (1 : Matrix n n ℂ))) = heat H τs.sum := by
    intro τs
    induction τs with
    | nil => simp [word, heat_zero]
    | cons τ t ih =>
      rw [List.sum_cons, Complex.ofReal_add, heat_add, ← ih]; simp [word]
  refine ⟨by simp [kadanoffBaym, h0], ?_, ?_, ?_⟩
  · intro p hp
    simp only [kadanoffBaym, List.mem_append, List.mem_map, List.mem_reverse] at hp
    rcases hp with (⟨U, h, rfl⟩ | ⟨U, h, rfl⟩) | ⟨τ, h, rfl⟩
    · exact ⟨le_rfl, by
        rw [Matrix.l2_opNorm_conjTranspose]; exact norm_le_one_of_unitary (hU U h)⟩
    · exact ⟨le_rfl, norm_le_one_of_unitary (hU U h)⟩
    · exact ⟨hτ τ h, norm_one_matrix_le⟩
  · simp [kadanoffBaym, Function.comp_def]
  · have e1 : word H (Us.map fun U => ((0 : ℝ), Uᴴ)) = (Us.map conjTranspose).prod := by
      simp [word, Function.comp_def, heat_zero]
    have e2 : word H (Us.reverse.map fun U => ((0 : ℝ), U)) = Us.reverse.prod := by
      simp [word, Function.comp_def, heat_zero]
    have happ : ∀ a b, word H (a ++ b) = word H a * word H b := by simp [word]
    rw [kadanoffBaym, happ, happ, e1, e2, hreal Us hU, one_mul, himag]

end ImpurityComplexity
