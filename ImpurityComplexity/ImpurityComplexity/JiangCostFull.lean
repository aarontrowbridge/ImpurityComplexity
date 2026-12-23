import ImpurityComplexity.JiangCost

/-!
# Cost of factorized configuration values (`cost_dark` and `cost_cfg`)

Closes the dark-factor cost `cost_dark` and full factorized configuration-value cost `cost_cfg`
for `H_ref = A ⊗ 1 + 1 ⊗ Q(h)`, with error relative to `Re Tr e^{-β H_ref}`.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix NormedSpace CTQMC Free
open scoped Matrix.Norms.L2Operator Kronecker

section Helpers

variable {L : ℕ}

private lemma desc_nonneg : ∀ {t : ℝ} {l : List ℝ}, Desc t l → 0 ≤ t
  | _, [], h => h
  | _, _ :: _, ⟨h1, h2⟩ => (desc_nonneg h2).trans h1

private lemma mergeL_length {α : Type*} (p : List Bool) (a b : ℕ → α) :
    (mergeL p a b).length = p.length := by
  induction p generalizing a b with
  | nil => rfl
  | cons c p ih => cases c <;> simp [mergeL, ih]

private lemma list_length_eq_count_true_add_false (p : List Bool) :
    p.length = p.count true + p.count false := by
  induction p with
  | nil => simp
  | cons c p ih => cases c <;> simp [ih] <;> omega

private lemma mergeL_mem_bounds {α : Type*} (p : List Bool) (a b : ℕ → α) :
    ∀ x ∈ mergeL p a b, (∃ k < p.count true, x = a k) ∨ (∃ l < p.count false, x = b l) := by
  induction p generalizing a b with
  | nil => intro x hx; simp [mergeL] at hx
  | cons c p ih =>
    intro x hx
    cases c with
    | true =>
      simp only [mergeL, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Or.inl ⟨0, by simp, rfl⟩
      · rcases ih (fun k => a (k + 1)) b x hx' with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
        · exact Or.inl ⟨k + 1, by simp; omega, rfl⟩
        · exact Or.inr ⟨l, by simpa using hl, rfl⟩
    | false =>
      simp only [mergeL, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Or.inr ⟨0, by simp, rfl⟩
      · rcases ih a (fun l => b (l + 1)) x hx' with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
        · exact Or.inl ⟨k, by simpa using hk, rfl⟩
        · exact Or.inr ⟨l + 1, by simp; omega, rfl⟩

private lemma norm_cr_le_one {u : Fin L → ℂ} (hu : ∑ q, ‖u q‖ ^ 2 ≤ 1) :
    ‖(Free.Op.cr u).mat‖ ≤ 1 := by
  set M : Fock L := Free.cr u
  have hconj : Mᴴ = Free.an (star u) := by
    have hcr : Free.cr u = (Free.an (star u))ᴴ := by
      rw [Free.an_conjTranspose, star_star]
    show (Free.cr u)ᴴ = Free.an (star u)
    rw [hcr, conjTranspose_conjTranspose]
  have hcar : Mᴴ * M + M * Mᴴ = ((∑ q, ‖u q‖ ^ 2 : ℝ) : ℂ) • (1 : Fock L) := by
    rw [hconj, Free.an_cr]
    congr 1
    simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖M.toEuclideanLin x‖ ≤ ‖x‖
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hinner : ∀ (N : Fock L),
        (@inner ℂ _ _ x ((Nᴴ * N).toEuclideanLin x)).re = ‖N.toEuclideanLin x‖ ^ 2 := fun N => by
      have h1 : @inner ℂ _ _ x ((Nᴴ * N).toEuclideanLin x) =
          @inner ℂ _ _ (N.toEuclideanLin x) (N.toEuclideanLin x) := by
        have hmul : (Nᴴ * N).toEuclideanLin x = Nᴴ.toEuclideanLin (N.toEuclideanLin x) := by
          ext S; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      rw [h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hsum := congrArg (fun A : Fock L => (@inner ℂ _ _ x (A.toEuclideanLin x)).re) hcar
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsum
    have h1 := hinner M
    have h2 : (@inner ℂ _ _ x ((M * Mᴴ).toEuclideanLin x)).re = ‖Mᴴ.toEuclideanLin x‖ ^ 2 := by
      simpa [conjTranspose_conjTranspose] using hinner Mᴴ
    have h3 : (@inner ℂ _ _ x ((1 : Fock L).toEuclideanLin x)).re = ‖x‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [h1, h2, h3] at hsum
    have hnonneg : 0 ≤ ‖Mᴴ.toEuclideanLin x‖ ^ 2 := sq_nonneg _
    have hle : (∑ q, ‖u q‖ ^ 2) * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    linarith
  nlinarith [norm_nonneg (M.toEuclideanLin x), norm_nonneg x]

private lemma norm_an_le_one {v : Fin L → ℂ} (hv : ∑ q, ‖v q‖ ^ 2 ≤ 1) :
    ‖(Free.Op.an v).mat‖ ≤ 1 := by
  have hstar : ∑ q, ‖(star v) q‖ ^ 2 ≤ 1 := by
    simpa [Pi.star_apply, norm_star] using hv
  have hcr := norm_cr_le_one hstar
  have heq : (Free.Op.an v).mat = ((Free.Op.cr (star v)).mat)ᴴ := by
    simp [Free.Op.mat, ← Free.an_conjTranspose]
  rw [heq, Matrix.l2_opNorm_conjTranspose]
  exact hcr

private lemma heat_trace_nonneg_and_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    0 ≤ (heat A (t : ℂ)).trace.re ∧ (heat A (t : ℂ)).trace.im = 0 := by
  set M : Matrix n n ℂ := exp ((-(t / 2 : ℝ) : ℂ) • A)
  have hM_herm : Mᴴ = M := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hA.eq, Complex.star_def,
      map_neg, Complex.conj_ofReal]
  have hfac : heat A (t : ℂ) = Mᴴ * M := by
    rw [hM_herm, heat, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left _).smul_right _), ← add_smul]
    congr 1
    rw [smul_neg, ← neg_smul]
    congr 1
    push_cast; ring
  have htr : (heat A (t : ℂ)).trace = ∑ i, ∑ j, ((‖M j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hfac, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [htr, Complex.re_sum, Complex.im_sum]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => by
      rw [Complex.ofReal_re]
      exact sq_nonneg _
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => Complex.ofReal_im _

private lemma one_le_heat_quad_trace_re {h : Matrix (Fin L) (Fin L) ℂ} (hh : h.IsHermitian) (β : ℝ) :
    1 ≤ (heat (quad h) (β : ℂ)).trace.re := by
  set M : Fock L := exp ((-(β / 2 : ℝ) : ℂ) • quad h)
  have hQ : (quad h).IsHermitian := quad_herm hh
  have hM_herm : Mᴴ = M := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hQ.eq, Complex.star_def,
      map_neg, Complex.conj_ofReal]
  have hfac : heat (quad h) (β : ℂ) = Mᴴ * M := by
    rw [hM_herm, heat, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl (quad h)).smul_left _).smul_right _), ← add_smul]
    congr 1
    rw [smul_neg, ← neg_smul]
    congr 1
    push_cast; ring
  have hdiag_nonneg : ∀ S : Finset (Fin L), 0 ≤ (heat (quad h) (β : ℂ) S S).re := fun S => by
    rw [hfac, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun T _ => ?_
    simp only [conjTranspose_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_nonneg _
  have hvac : heat (quad h) (β : ℂ) ∅ ∅ = 1 := by
    have : heat (quad h) (β : ℂ) = exp (-((β : ℂ) • quad h)) := by rw [heat, smul_neg]
    rw [this]
    exact Free.vac_entry (Free.exp_vac h (β : ℂ))
  rw [Matrix.trace, Complex.re_sum]
  have hmem : (∅ : Finset (Fin L)) ∈ Finset.univ := Finset.mem_univ _
  calc (1 : ℝ) = (heat (quad h) (β : ℂ) ∅ ∅).re := by rw [hvac]; simp
    _ ≤ ∑ S ∈ Finset.univ, (heat (quad h) (β : ℂ) S S).re :=
        Finset.single_le_sum (fun S _ => hdiag_nonneg S) hmem

private lemma norm_entry_le_one_of_sq_sum {u : Fin L → ℂ} (hu : ∑ q, ‖u q‖ ^ 2 ≤ 1) (q : Fin L) :
    ‖u q‖ ≤ 1 := by
  have hsq : ‖u q‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖u i‖) (Finset.mem_univ q)).trans hu
  nlinarith [norm_nonneg (u q)]

end Helpers

section Dark

variable {L : ℕ}

/-- **Dark factor.** Computes the dark Gaussian trace to error `3ε · Re Tr e^{-β Q(h)}`. -/
theorem cost_dark {Ω : Type*} {S : Set (Ω → ℂ)} {r : ℕ} (hL : 0 < L) (p : List Bool)
    (hp1 : p.count true = r) (hp2 : p.count false = r) (h : Ω → Matrix (Fin L) (Fin L) ℂ)
    (β : Ω → ℝ) (s t : Ω → ℕ → ℝ) (u v : Ω → ℕ → Fin L → ℂ) {J B ε : ℝ} (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : ∀ ω, (h ω).IsHermitian)
    (hhJ : ∀ ω, ‖h ω‖ ≤ J) (hβ : ∀ ω, β ω ≤ B)
    (hdesc : ∀ ω, Desc (β ω) (mergeL p (s ω) (t ω))) (hs : ∀ ω k, |s ω k| ≤ B)
    (ht : ∀ ω l, |t ω l| ≤ B) (hu : ∀ ω k, ∑ q, ‖u ω k q‖ ^ 2 ≤ 1)
    (hv : ∀ ω l, ∑ q, ‖v ω l q‖ ^ 2 ≤ 1) (ih : mEnt h ⊆ S) (iβ : (fun ω => (β ω : ℂ)) ∈ S)
    (is : vEnt (fun ω (k : Fin r) => (s ω k : ℂ)) ⊆ S)
    (it : vEnt (fun ω (l : Fin r) => (t ω l : ℂ)) ⊆ S)
    (iu : mEnt (fun ω => of fun (k : Fin r) q => u ω k q) ⊆ S)
    (iv : mEnt (fun ω => of fun (l : Fin r) q => v ω l q) ⊆ S) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes S {z} k ∧
      (k : ℝ) ≤ 20 * (L + r + 1) ^ 4 * (B * J + wOrder (L + r) (B * J) ε + 4) +
        10 * (L + 1) ^ 4 * (B * J + gtOrder L (B * J) ε + 4) + 1 ∧
      ∀ ω, ‖z ω - trace (chainL (quad (h ω)) (β ω) (mergeL p
          (fun k => (s ω k, (Free.Op.cr (u ω k)).mat))
          (fun l => (t ω l, (Free.Op.an (v ω l)).mat))))‖ ≤
        3 * ε * (heat (quad (h ω)) (β ω : ℂ)).trace.re := by
  have hβ0 : ∀ ω, 0 ≤ β ω ∧ β ω ≤ B := fun ω => ⟨desc_nonneg (hdesc ω), hβ ω⟩
  obtain ⟨z_c, k_c, hc_comp, hc_k, hc_err⟩ := cost_wick hL p hp1 hp2 h β s t u v hJ hB hε hε1
    hh hhJ hβ0 hs ht (fun ω k q => norm_entry_le_one_of_sq_sum (hu ω k) q)
    (fun ω l q => norm_entry_le_one_of_sq_sum (hv ω l) q)
  obtain ⟨z_Z, k_Z, hZ_comp, hZ_k, hZ_err⟩ := cost_gaussTrace hL h β hJ hB hε hε1 hh hhJ hβ0
  have hSc : mEnt h ∪ ({fun ω => (β ω : ℂ)} ∪
      (vEnt (fun ω (k : Fin r) => (s ω k : ℂ)) ∪ (vEnt (fun ω (l : Fin r) => (t ω l : ℂ)) ∪
      (mEnt (fun ω => of fun (k : Fin r) q => u ω k q) ∪
        mEnt (fun ω => of fun (l : Fin r) q => v ω l q))))) ⊆ S := by
    refine Set.union_subset ih (Set.union_subset (Set.singleton_subset_iff.mpr iβ)
      (Set.union_subset is (Set.union_subset it (Set.union_subset iu iv))))
  have hSZ : mEnt h ∪ {fun ω => (β ω : ℂ)} ⊆ S :=
    Set.union_subset ih (Set.singleton_subset_iff.mpr iβ)
  have hc_S : Computes S {z_c} k_c := hc_comp.mono hSc Set.Subset.rfl le_rfl
  have hZ_S : Computes S {z_Z} k_Z := hZ_comp.mono hSZ Set.Subset.rfl le_rfl
  have hboth : Computes S ({z_c} ∪ {z_Z}) (k_c + k_Z) := hc_S.union hZ_S
  have hprod_comp : Computes S {fun ω => z_c ω * z_Z ω} (k_c + k_Z + 1) :=
    hboth.bind fun S' _ hT =>
      cost_mul (hT (Set.mem_union_left _ rfl)) (hT (Set.mem_union_right _ rfl))
  refine ⟨fun ω => z_c ω * z_Z ω, k_c + k_Z + 1, hprod_comp, ?_, fun ω => ?_⟩
  · push_cast; linarith
  · set Z : ℂ := (heat (quad (h ω)) (β ω : ℂ)).trace
    have hZeq : trace (exp (-((β ω : ℂ) • quad (h ω)))) = Z := by
      simp [Z, heat, smul_neg]
    have hZ1 : 1 ≤ Z.re := one_le_heat_quad_trace_re (hh ω) (β ω)
    have hZim : Z.im = 0 := (heat_trace_nonneg_and_im_zero (quad_herm (hh ω)) (β ω)).2
    have hZnorm : ‖Z‖ = Z.re := by
      have hZre_nonneg : 0 ≤ Z.re := by linarith
      rw [Complex.norm_eq_sqrt_sq_add_sq, hZim, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq hZre_nonneg]
    have hZne : Z ≠ 0 := by
      intro h0
      have : Z.re = 0 := by rw [h0]; simp
      linarith
    let lst : List (ℝ × Fock L) := mergeL p (fun k => (s ω k, (Free.Op.cr (u ω k)).mat))
      (fun l => (t ω l, (Free.Op.an (v ω l)).mat))
    set tr : ℂ := trace (chainL (quad (h ω)) (β ω) lst)
    set corrV : ℂ := Free.corr (h ω) (β ω) p (fun k => (s ω k : ℂ)) (fun l => (t ω l : ℂ))
      (u ω) (v ω)
    have htr_eq : tr = corrV * Z := by
      have h1 : lst = (mergeL p (fun k => (s ω k, Free.Op.cr (u ω k)))
          (fun l => (t ω l, Free.Op.an (v ω l)))).map (fun x => (x.1, x.2.mat)) := by
        simp only [lst, Free.map_mergeL]
      have h2 : chainL (quad (h ω)) (β ω) lst =
          Free.tord (h ω) (β ω : ℂ) (mergeL p (fun k => ((s ω k : ℂ), Free.Op.cr (u ω k)))
            (fun l => ((t ω l : ℂ), Free.Op.an (v ω l)))) := by
        rw [h1, chainL_quad, Free.map_mergeL]
      rw [show tr = trace (chainL (quad (h ω)) (β ω) lst) from rfl, h2]
      unfold corrV Free.corr
      rw [hZeq, div_mul_cancel₀ _ hZne]
    have hcorr_le : ‖corrV‖ ≤ 1 := by
      have hlst_fst : lst.map Prod.fst = mergeL p (s ω) (t ω) := by
        simp only [lst, Free.map_mergeL]
      have hlst_norm : ∀ x ∈ lst, ‖x.2‖ ≤ 1 := by
        intro x hx
        rcases mergeL_mem_bounds p _ _ x hx with ⟨k, -, rfl⟩ | ⟨l, -, rfl⟩
        · exact norm_cr_le_one (hu ω k)
        · exact norm_an_le_one (hv ω l)
      have htr_le : ‖tr‖ ≤ Z.re := by
        have h1 : ‖(1 : Fock L)‖ ≤ 1 := norm_one_matrix_le
        have hbd := norm_trace_chainL_le (quad_herm (hh ω)) (by rw [hlst_fst]; exact hdesc ω)
          hlst_norm h1
        rw [Matrix.one_mul] at hbd
        exact hbd
      rw [htr_eq, norm_mul, hZnorm] at htr_le
      nlinarith
    have hZc_err : ‖z_c ω - corrV‖ ≤ ε := hc_err ω
    have hZZ_err : ‖z_Z ω - Z‖ ≤ ε := by rw [← hZeq]; exact hZ_err ω
    have hzZ_norm : ‖z_Z ω‖ ≤ Z.re + ε := by
      have := norm_sub_norm_le (z_Z ω) Z
      linarith [hZnorm]
    have hsplit : z_c ω * z_Z ω - tr = (z_c ω - corrV) * z_Z ω + corrV * (z_Z ω - Z) := by
      rw [htr_eq]; ring
    rw [hsplit]
    calc ‖(z_c ω - corrV) * z_Z ω + corrV * (z_Z ω - Z)‖
        ≤ ‖(z_c ω - corrV) * z_Z ω‖ + ‖corrV * (z_Z ω - Z)‖ := norm_add_le _ _
      _ = ‖z_c ω - corrV‖ * ‖z_Z ω‖ + ‖corrV‖ * ‖z_Z ω - Z‖ := by rw [norm_mul, norm_mul]
      _ ≤ ε * (Z.re + ε) + 1 * ε := by gcongr
      _ ≤ 3 * ε * Z.re := by nlinarith

end Dark

section Cfg

variable {Ω : Type*} {S : Set (Ω → ℂ)} {d L r : ℕ}

/-- **Cost of a configuration value** for `H_ref = A ⊗ 1 + 1 ⊗ Q(h)`. -/
theorem cost_cfg (hd : 0 < d) (hL : 0 < L) (p : List Bool) (hp1 : p.count true = r)
    (hp2 : p.count false = r) (A X : Ω → Matrix (Fin d) (Fin d) ℂ)
    (h : Ω → Matrix (Fin L) (Fin L) ℂ) (β : Ω → ℝ) (s t : Ω → ℕ → ℝ)
    (Bc Ba : Ω → ℕ → Matrix (Fin d) (Fin d) ℂ) (u v : Ω → ℕ → Fin L → ℂ)
    {Λ J B ε : ℝ} (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : ∀ ω, (A ω).IsHermitian) (hAΛ : ∀ ω, ‖A ω‖ ≤ Λ) (hh : ∀ ω, (h ω).IsHermitian)
    (hhJ : ∀ ω, ‖h ω‖ ≤ J) (hβ : ∀ ω, β ω ≤ B)
    (hdesc : ∀ ω, Desc (β ω) (mergeL p (s ω) (t ω))) (hs : ∀ ω k, |s ω k| ≤ B)
    (ht : ∀ ω l, |t ω l| ≤ B) (hX : ∀ ω, ‖X ω‖ ≤ 1) (hBc : ∀ ω k, ‖Bc ω k‖ ≤ 1)
    (hBa : ∀ ω l, ‖Ba ω l‖ ≤ 1) (hu : ∀ ω k, ∑ q, ‖u ω k q‖ ^ 2 ≤ 1)
    (hv : ∀ ω l, ∑ q, ‖v ω l q‖ ^ 2 ≤ 1)
    (iA : mEnt A ⊆ S) (iX : mEnt X ⊆ S) (ih : mEnt h ⊆ S) (iβ : (fun ω => (β ω : ℂ)) ∈ S)
    (is : vEnt (fun ω (k : Fin r) => (s ω k : ℂ)) ⊆ S)
    (it : vEnt (fun ω (l : Fin r) => (t ω l : ℂ)) ⊆ S)
    (iBc : ∀ k < r, mEnt (fun ω => Bc ω k) ⊆ S) (iBa : ∀ l < r, mEnt (fun ω => Ba ω l) ⊆ S)
    (iu : mEnt (fun ω => of fun (k : Fin r) q => u ω k q) ⊆ S)
    (iv : mEnt (fun ω => of fun (l : Fin r) q => v ω l q) ⊆ S) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes S {z} k ∧
      (k : ℝ) ≤ 6 * (2 * r + 2) * (d + 1) ^ 3 * (B * Λ + chOrder (2 * r) (B * Λ) ε + 4) +
        20 * (L + r + 1) ^ 4 * (B * J + wOrder (L + r) (B * J) ε + 4) +
        10 * (L + 1) ^ 4 * (B * J + gtOrder L (B * J) ε + 4) + 2 ∧
      ∀ ω, ‖z ω - trace ((X ω ⊗ₖ 1) * chainL (A ω ⊗ₖ 1 + 1 ⊗ₖ quad (h ω)) (β ω)
          (kronList (cfgList p (s ω) (t ω) (Bc ω) (Ba ω) (u ω) (v ω))))‖ ≤
        7 * ε * (heat (A ω ⊗ₖ 1 + 1 ⊗ₖ quad (h ω)) (β ω : ℂ)).trace.re := by
  let l₀ : List ((Ω → ℝ) × (Ω → Matrix (Fin d) (Fin d) ℂ)) :=
    mergeL p (fun k => (fun ω => s ω k, fun ω => Bc ω k))
      (fun l => (fun ω => t ω l, fun ω => Ba ω l))
  have hl₀_len : l₀.length = 2 * r := by
    rw [mergeL_length, list_length_eq_count_true_add_false, hp1, hp2]; ring
  have hl₀_inst : ∀ ω, inst l₀ ω = fstL (cfgList p (s ω) (t ω) (Bc ω) (Ba ω) (u ω) (v ω)) := fun ω => by
    simp only [l₀, inst, fstL, cfgList, Free.map_mergeL]
  have hl₀_fst : ∀ ω, (inst l₀ ω).map Prod.fst = mergeL p (s ω) (t ω) := fun ω => by
    simp only [hl₀_inst, fstL, cfgList, Free.map_mergeL]
  have hl₀_norm : ∀ x ∈ l₀, ∀ ω, ‖x.2 ω‖ ≤ 1 := by
    intro x hx ω
    rcases mergeL_mem_bounds p _ _ x hx with ⟨k, -, rfl⟩ | ⟨l, -, rfl⟩
    · exact hBc ω k
    · exact hBa ω l
  have hl₀_in : ∀ x ∈ l₀, (fun ω => (x.1 ω : ℂ)) ∈ S ∧ mEnt x.2 ⊆ S := by
    intro x hx
    rcases mergeL_mem_bounds p _ _ x hx with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
    · rw [hp1] at hk
      exact ⟨is ⟨⟨k, hk⟩, rfl⟩, iBc k hk⟩
    · rw [hp2] at hl
      exact ⟨it ⟨⟨l, hl⟩, rfl⟩, iBa l hl⟩
  obtain ⟨z_a, k_a, ha_comp, ha_k, ha_err⟩ := cost_heatTrace hd l₀ A X β hΛ hB hε hε1 hA hAΛ hβ
    (fun ω => by rw [hl₀_fst]; exact hdesc ω) hX hl₀_norm iA iX iβ hl₀_in
  obtain ⟨z_D, k_D, hD_comp, hD_k, hD_err⟩ := cost_dark hL p hp1 hp2 h β s t u v hJ hB hε hε1
    hh hhJ hβ hdesc hs ht hu hv ih iβ is it iu iv
  have hboth : Computes S ({z_a} ∪ {z_D}) (k_a + k_D) := ha_comp.union hD_comp
  have hprod_comp : Computes S {fun ω => z_a ω * z_D ω} (k_a + k_D + 1) :=
    hboth.bind fun S' _ hT =>
      cost_mul (hT (Set.mem_union_left _ rfl)) (hT (Set.mem_union_right _ rfl))
  refine ⟨fun ω => z_a ω * z_D ω, k_a + k_D + 1, hprod_comp, ?_, fun ω => ?_⟩
  · rw [hl₀_len] at ha_k
    push_cast at ha_k ⊢
    linarith
  · set a : ℂ := trace (X ω * chainL (A ω) (β ω)
      (fstL (cfgList p (s ω) (t ω) (Bc ω) (Ba ω) (u ω) (v ω))))
    set D : ℂ := trace (chainL (quad (h ω)) (β ω)
      (sndL (cfgList p (s ω) (t ω) (Bc ω) (Ba ω) (u ω) (v ω))))
    set ZA : ℝ := (heat (A ω) (β ω : ℂ)).trace.re
    set ZQ : ℝ := (heat (quad (h ω)) (β ω : ℂ)).trace.re
    have hsplit_tr : trace ((X ω ⊗ₖ 1) * chainL (A ω ⊗ₖ 1 + 1 ⊗ₖ quad (h ω)) (β ω)
        (kronList (cfgList p (s ω) (t ω) (Bc ω) (Ba ω) (u ω) (v ω)))) = a * D :=
      trace_kron_chainL (A ω) (X ω) (quad (h ω)) (β ω) _
    have hZ_prod : (heat (A ω ⊗ₖ 1 + 1 ⊗ₖ quad (h ω)) (β ω : ℂ)).trace.re = ZA * ZQ := by
      rw [heat_kron', trace_kronecker, Complex.mul_re,
        (heat_trace_nonneg_and_im_zero (hA ω) (β ω)).2,
        (heat_trace_nonneg_and_im_zero (quad_herm (hh ω)) (β ω)).2]
      ring
    have hZA0 : 0 ≤ ZA := (heat_trace_nonneg_and_im_zero (hA ω) (β ω)).1
    have hZQ0 : 0 ≤ ZQ := (heat_trace_nonneg_and_im_zero (quad_herm (hh ω)) (β ω)).1
    have hza_err : ‖z_a ω - a‖ ≤ ε * ZA := by
      simpa [a, ZA, hl₀_inst] using ha_err ω
    have hsnd : sndL (cfgList p (s ω) (t ω) (Bc ω) (Ba ω) (u ω) (v ω)) =
        mergeL p (fun k => (s ω k, (Free.Op.cr (u ω k)).mat))
          (fun l => (t ω l, (Free.Op.an (v ω l)).mat)) := by
      simp [sndL, cfgList, Free.map_mergeL]
    have hzD_err : ‖z_D ω - D‖ ≤ 3 * ε * ZQ := by
      simpa [D, ZQ, hsnd] using hD_err ω
    have ha_norm : ‖a‖ ≤ ZA := by
      have hfst_norm : ∀ x ∈ fstL (cfgList p (s ω) (t ω) (Bc ω) (Ba ω) (u ω) (v ω)), ‖x.2‖ ≤ 1 := by
        rw [← hl₀_inst]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hl₀_norm y hy ω
      have hfst_t : (fstL (cfgList p (s ω) (t ω) (Bc ω) (Ba ω) (u ω) (v ω))).map Prod.fst =
          mergeL p (s ω) (t ω) := by
        rw [← hl₀_inst, hl₀_fst]
      exact norm_trace_chainL_le (hA ω) (by rw [hfst_t]; exact hdesc ω) hfst_norm (hX ω)
    have hD_norm : ‖D‖ ≤ ZQ := by
      rw [show D = trace (chainL (quad (h ω)) (β ω)
        (mergeL p (fun k => (s ω k, (Free.Op.cr (u ω k)).mat))
          (fun l => (t ω l, (Free.Op.an (v ω l)).mat)))) by rw [← hsnd]]
      have hlst_t : (mergeL p (fun k => (s ω k, (Free.Op.cr (u ω k)).mat))
          (fun l => (t ω l, (Free.Op.an (v ω l)).mat))).map Prod.fst = mergeL p (s ω) (t ω) := by
        simp [Free.map_mergeL]
      have hlst_norm : ∀ x ∈ mergeL p (fun k => (s ω k, (Free.Op.cr (u ω k)).mat))
          (fun l => (t ω l, (Free.Op.an (v ω l)).mat)), ‖x.2‖ ≤ 1 := by
        intro x hx
        rcases mergeL_mem_bounds p _ _ x hx with ⟨k, -, rfl⟩ | ⟨l, -, rfl⟩
        · exact norm_cr_le_one (hu ω k)
        · exact norm_an_le_one (hv ω l)
      have h1 : ‖(1 : Fock L)‖ ≤ 1 := norm_one_matrix_le
      have hbd := norm_trace_chainL_le (quad_herm (hh ω)) (by rw [hlst_t]; exact hdesc ω)
        hlst_norm h1
      simpa [ZQ, Matrix.one_mul] using hbd
    have hzD_norm : ‖z_D ω‖ ≤ 4 * ZQ := by
      have := norm_sub_norm_le (z_D ω) D
      nlinarith
    rw [hsplit_tr, hZ_prod]
    have hsplit : z_a ω * z_D ω - a * D = (z_a ω - a) * z_D ω + a * (z_D ω - D) := by ring
    rw [hsplit]
    calc ‖(z_a ω - a) * z_D ω + a * (z_D ω - D)‖
        ≤ ‖(z_a ω - a) * z_D ω‖ + ‖a * (z_D ω - D)‖ := norm_add_le _ _
      _ = ‖z_a ω - a‖ * ‖z_D ω‖ + ‖a‖ * ‖z_D ω - D‖ := by rw [norm_mul, norm_mul]
      _ ≤ (ε * ZA) * (4 * ZQ) + ZA * (3 * ε * ZQ) := by gcongr
      _ = 7 * ε * (ZA * ZQ) := by ring

end Cfg

end ImpurityComplexity.Arith
