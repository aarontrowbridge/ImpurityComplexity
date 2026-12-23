import ImpurityComplexity.GroundIso

/-!
# Orbitals of the bath as modes of a small Fock space

For orthonormal orbitals `e a` there is exactly one `Φ` with `OrbIso e Φ` (`exists_orbIso`,
`OrbIso.unique`): place the `M` ancilla modes at the first positions of the bath and rotate the bath
so that these positions become the orbitals. `ground_weight`: if the orbitals `e` contain the orbitals
of the channels up to `ζ`, a ground state of the discrete model lies in the range of `orbJ Φ` up to
`θ + O(ζ)`. The same holds for the part with fewer than `K` quanta (`ground_weight_keep`).
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange DiscreteModel ComplexConjugate ContinuousLinearMap
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace

variable {m L M n₀ : ℕ}

/-! ## Modes placed at some positions of the bath -/

/-- The mode `a` is placed at the position `ι a`. -/
def incl (ι : Fin M ↪o Fin L) : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ := fun S T =>
  if S = T.map ι.toEmbedding then 1 else 0

variable (ι : Fin M ↪o Fin L)

lemma mul_incl {c : Type*} (X : Matrix c (Finset (Fin L)) ℂ) (r : c) (T : Finset (Fin M)) :
    (X * incl ι) r T = X r (T.map ι.toEmbedding) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (T.map ι.toEmbedding)]
  · simp [incl]
  · intro R _ hR; simp [incl, hR]
  · simp

lemma incl_mul {c : Type*} (X : Matrix (Finset (Fin M)) c ℂ) (R : Finset (Fin M)) (r : c) :
    (incl ι * X) (R.map ι.toEmbedding) r = X R r := by
  rw [Matrix.mul_apply, Finset.sum_eq_single R]
  · simp [incl]
  · intro T _ hT; simp [incl, Finset.map_inj, hT.symm]
  · simp

lemma incl_mul_zero {c : Type*} (X : Matrix (Finset (Fin M)) c ℂ) {S : Finset (Fin L)}
    (hS : ∀ R : Finset (Fin M), S ≠ R.map ι.toEmbedding) (r : c) : (incl ι * X) S r = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun R _ => by simp [incl, hS R]

lemma incl_iso : (incl ι)ᴴ * incl ι = 1 := by
  ext S T
  rw [mul_incl, conjTranspose_apply, incl, Matrix.one_apply]
  simp only [Finset.map_inj, eq_comm (a := T)]
  split_ifs <;> simp

lemma incl_proj : incl ι * (incl ι)ᴴ =
    diagonal fun S => if S ⊆ Finset.univ.map ι.toEmbedding then 1 else 0 := by
  ext S T
  rw [Matrix.diagonal_apply]
  by_cases h : ∃ R : Finset (Fin M), S = R.map ι.toEmbedding
  · obtain ⟨R, rfl⟩ := h
    have h1 : R.map ι.toEmbedding ⊆ Finset.univ.map ι.toEmbedding :=
      Finset.map_subset_map.mpr (Finset.subset_univ R)
    rw [incl_mul, conjTranspose_apply, incl, ite_eq_left h1]
    simp only [eq_comm (a := T)]
    split_ifs <;> simp
  · have h1 : ¬ S ⊆ Finset.univ.map ι.toEmbedding := fun h2 => by
      obtain ⟨R, -, hR⟩ := Finset.subset_map_iff.mp h2
      exact h ⟨R, hR⟩
    rw [incl_mul_zero ι _ (fun R hR => h ⟨R, hR⟩), ite_eq_right h1, ite_self]

lemma sgn_map (a : Fin M) (R : Finset (Fin M)) : sgn (ι a) (R.map ι.toEmbedding) = sgn a R := by
  have : (R.map ι.toEmbedding).filter (· < ι a) = (R.filter (· < a)).map ι.toEmbedding := by
    rw [Finset.filter_map]; congr 1; ext b; simp
  rw [sgn, sgn, this, Finset.card_map]

/-- The placement respects the annihilators because it keeps the order of the modes. -/
lemma jw_incl (a : Fin M) : jw (ι a) * incl ι = incl ι * jw a := by
  ext S T
  rw [mul_incl]
  by_cases h : ∃ R : Finset (Fin M), S = R.map ι.toEmbedding
  · obtain ⟨R, rfl⟩ := h
    rw [incl_mul, jw, jw, sgn_map]
    have h1 : insert (ι a) (R.map ι.toEmbedding) = (insert a R).map ι.toEmbedding := by
      rw [Finset.map_insert]; rfl
    have h2 : ι a ∈ R.map ι.toEmbedding ↔ a ∈ R := Finset.mem_map' ι.toEmbedding
    simp only [h1, h2, Finset.map_inj]
  · rw [incl_mul_zero ι _ (fun R hR => h ⟨R, hR⟩), jw, ite_eq_right]
    rintro ⟨h1, h2⟩
    refine h ⟨T.erase a, ?_⟩
    rw [Finset.map_erase, h2]
    exact (Finset.erase_insert h1).symm

lemma jw_incl_zero {k : Fin L} (hk : k ∉ Set.range ι) : jw k * incl ι = 0 := by
  ext S T
  rw [mul_incl, jw, ite_eq_right, Matrix.zero_apply]
  rintro ⟨-, h2⟩
  have h3 : k ∈ T.map ι.toEmbedding := h2 ▸ Finset.mem_insert_self k S
  obtain ⟨a, -, ha⟩ := Finset.mem_map.mp h3
  exact hk ⟨a, ha⟩

/-! ## Existence and uniqueness -/

variable {e : Fin M → EuclideanSpace ℂ (Fin L)} {Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ}

lemma jw_mul' {c : Type*} (p : Fin L) (X : Matrix (Finset (Fin L)) c ℂ) (S : Finset (Fin L)) (r : c) :
    (jw p * X) S r = if p ∉ S then sgn p S * X (insert p S) r else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (insert p S)]
  · by_cases h : p ∈ S <;> simp [jw, h]
  · intro U _ hU; simp [jw, hU]
  · simp

lemma bmode_single (p : Fin L) : bmode (EuclideanSpace.single p 1) = jw p := by
  rw [bmode, Finset.sum_eq_single p] <;> simp +contextual

/-- `Φ` with the rotation that produces it. The vectors `u k` with `k ∉ I` are orthogonal to `e`. -/
lemma exists_orbIso_rotation (he : Orthonormal ℂ e) :
    ∃ Φ, OrbIso e Φ ∧ ∃ (u : Fin L → EuclideanSpace ℂ (Fin L)) (I : Finset (Fin L)) (𝒰 : Fock L),
      Orthonormal ℂ u ∧ (∀ k ∉ I, ∀ a, ⟪u k, e a⟫_ℂ = 0) ∧ 𝒰 * 𝒰ᴴ = 1 ∧
      (∀ k, 𝒰 * jw k * 𝒰ᴴ = ∑ p, rowU u k p • jw p) ∧
      Φ * Φᴴ = 𝒰 * diagonal (fun S => if S ⊆ I then 1 else 0) * 𝒰ᴴ := by
  have hM : M ≤ L := by simpa using he.linearIndependent.fintype_card_le_finrank
  let ι : Fin M ↪o Fin L := Fin.castLEOrderEmb hM
  obtain ⟨u, h1, h2, -⟩ := exists_unitary_extension ι.toEmbedding he
  obtain ⟨𝒰, h3, h4, h5, h6, h7⟩ := exists_fock_rotation h2
  have hcard : ∀ S T, 𝒰 S T ≠ 0 → S.card = T.card := by
    intro S T h
    have h8 := congrFun (congrFun (h6 fun k => (k : ℂ)).eq S) T
    rw [mul_diagonal, diagonal_mul, mul_comm] at h8
    exact_mod_cast (mul_right_cancel₀ h h8).symm
  refine ⟨𝒰 * incl ι, ⟨?_, ?_, ?_, ?_⟩, u, Finset.univ.map ι.toEmbedding, 𝒰, u.orthonormal, ?_, h4, h5,
    ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc 𝒰ᴴ, h3, Matrix.one_mul, incl_iso]
  · intro S
    have h8 := congrFun (congrFun h7 S) ∅
    rw [vacB, Matrix.mul_single_apply_same, mul_one, Matrix.single_apply] at h8
    rw [mul_incl, Finset.map_empty, h8]
    simp [eq_comm]
  · intro S T h
    rw [mul_incl] at h
    rw [hcard _ _ h, Finset.card_map]
  · intro v
    have h8 : 𝒰ᴴ * bmode v * 𝒰 = ∑ k, ⟪v, u k⟫_ℂ • jw k := by
      simp only [bmode, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        fock_rotation_inv h2 h3 h5, Finset.smul_sum, smul_smul, PiLp.inner_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
      simp [rowU, mul_comm]
    have h9 : bmode v * 𝒰 = 𝒰 * ∑ k, ⟪v, u k⟫_ℂ • jw k := by
      rw [← h8, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul]
    rw [← Matrix.mul_assoc, h9, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι.toEmbedding)), Finset.sum_map]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [h1 a]
      exact congrArg _ (jw_incl ι a)
    · intro k _ hk
      rw [jw_incl_zero ι (fun ⟨a, ha⟩ => hk (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)), smul_zero]
  · intro k hk a
    rw [← h1 a]
    refine u.orthonormal.2 fun h => hk ?_
    rw [h]; exact Finset.mem_map_of_mem _ (Finset.mem_univ a)
  · rw [conjTranspose_mul, ← incl_proj]; simp only [Matrix.mul_assoc]

/-- **Orthonormal orbitals of the bath are the modes of a small Fock space.** -/
theorem exists_orbIso (he : Orthonormal ℂ e) : ∃ Φ, OrbIso e Φ :=
  (exists_orbIso_rotation he).imp fun _ h => h.1

/-- `Φ` is determined by the orbitals. -/
theorem OrbIso.unique {Φ' : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ} (h : OrbIso e Φ)
    (h' : OrbIso e Φ') : Φ = Φ' := by
  have key : ∀ (k : ℕ) (T : Finset (Fin M)), T.card = k → ∀ S, Φ S T = Φ' S T := by
    intro k
    induction k with
    | zero =>
      intro T hT S
      rw [Finset.card_eq_zero.mp hT, h.vac, h'.vac]
    | succ k ih =>
      intro T hT S
      rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · have h0 : ∀ {Ψ}, OrbIso e Ψ → Ψ ∅ T = 0 := fun hΨ => by
          by_contra h1
          have := hΨ.card _ _ h1
          simp [hT] at this
        rw [h0 h, h0 h']
      · have h1 : ∀ {Ψ}, OrbIso e Ψ → sgn p (S.erase p) * Ψ S T =
            ∑ R, Ψ (S.erase p) R * (∑ a, ⟪EuclideanSpace.single p (1 : ℂ), e a⟫_ℂ • jw a) R T :=
          fun {Ψ} hΨ => by
            have h2 := congrFun (congrFun (hΨ.ann (EuclideanSpace.single p 1)) (S.erase p)) T
            rwa [bmode_single, jw_mul', ite_eq_left (Finset.notMem_erase p S), Finset.insert_erase hp,
              Matrix.mul_apply] at h2
        have h3 : sgn p (S.erase p) * Φ S T = sgn p (S.erase p) * Φ' S T := by
          rw [h1 h, h1 h']
          refine Finset.sum_congr rfl fun R _ => ?_
          by_cases hR : R.card = k
          · rw [ih R hR]
          · have h4 : (∑ a, ⟪EuclideanSpace.single p (1 : ℂ), e a⟫_ℂ • jw a) R T = 0 := by
              rw [Matrix.sum_apply]
              refine Finset.sum_eq_zero fun a _ => ?_
              have h5 : jw a R T = 0 := by
                by_contra h6
                exact hR (Nat.succ_injective ((jw_card h6).trans hT))
              rw [Matrix.smul_apply, h5, smul_zero]
            rw [h4, mul_zero, mul_zero]
        have h4 := congrArg (sgn p (S.erase p) * ·) h3
        simpa only [← mul_assoc, sgn_mul_self, one_mul] using h4
  ext S T
  exact key _ T rfl S

/-! ## The weight of a ground state outside the range -/

lemma orbJ_proj (Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ) :
    orbJ (m := m) Φ * (orbJ Φ)ᴴ = onBath (Finset (Fin m)) (Φ * Φᴴ) := by
  rw [orbJ, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, onBath]

/-- The part outside the modes `I` after a rotation of the bath. -/
lemma norm_sub_rotated {𝒰 : Fock L} (hU : 𝒰 * 𝒰ᴴ = 1) (I : Finset (Fin L))
    (χ : EuclideanSpace ℂ (Occ m L)) :
    ‖χ - op (onBath _ (𝒰 * diagonal (fun S => if S ⊆ I then 1 else 0) * 𝒰ᴴ)) χ‖ ^ 2 =
      ∑ x : Occ m L with ¬ x.2 ⊆ I, ‖op (onBath _ 𝒰)ᴴ χ x‖ ^ 2 := by
  have e1 : ∀ X Y : Fock L, onBath (Finset (Fin m)) (X * Y) = onBath _ X * onBath _ Y := fun X Y => by
    rw [onBath, onBath, onBath, ← mul_kronecker_mul, Matrix.one_mul]
  have e2 : ∀ X : Fock L, onBath (Finset (Fin m)) Xᴴ = (onBath _ X)ᴴ := fun X => by
    rw [onBath, onBath, conjTranspose_kronecker, conjTranspose_one]
  have e3 : onBath (Finset (Fin m)) (diagonal fun S : Finset (Fin L) => if S ⊆ I then (1 : ℂ) else 0) =
      diagonal fun x : Occ m L => if x.2 ⊆ I then 1 else 0 := by
    rw [onBath, ← diagonal_one, diagonal_kronecker_diagonal]; simp
  have hV : onBath (Finset (Fin m)) 𝒰 * (onBath _ 𝒰)ᴴ = 1 := by
    rw [← e2, ← e1, hU, onBath, one_kronecker_one]
  have hV' := mul_eq_one_comm.mp hV
  set φ := op (onBath _ 𝒰)ᴴ χ with hφ
  have h1 : χ - op (onBath _ (𝒰 * diagonal (fun S => if S ⊆ I then 1 else 0) * 𝒰ᴴ)) χ =
      op (onBath _ 𝒰) (φ - op (diagonal fun x : Occ m L => if x.2 ⊆ I then 1 else 0) φ) := by
    rw [map_sub, hφ, ← op_mul_apply, hV, op_one_apply, ← op_mul_apply, ← op_mul_apply, e1, e1, e2, e3]
  rw [h1, norm_op_unitary hV', EuclideanSpace.norm_sq_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : op (diagonal fun x : Occ m L => if x.2 ⊆ I then 1 else 0) φ x =
      (if x.2 ⊆ I then 1 else 0) * φ x := by rw [ofLp_toEuclideanCLM, mulVec_diagonal]
  rw [PiLp.sub_apply, h2]
  split_ifs <;> simp

variable {D : DiscreteModel m L} {Δ E Λ v : ℝ}

/-- The orbital of a channel is an orbital of `lem:orbitals`. -/
lemma orb_eq (E : ℝ) (c : Fin (m + m)) (j : Fin (n₀ + 1)) :
    orb (fun p => |D.ε p|) (amp1 D) E c j = orbV D E n₀ (finProdFinEquiv (c, j)) := by
  ext p
  simp only [orb, orbV, gamp, amp, gφ, gch, chp, Equiv.symm_apply_apply, poleFun, map_mul, map_pow,
    map_inv₀, map_sub, Complex.conj_ofReal, Complex.conj_I, mul_one, neg_mul, sub_neg_eq_add]

lemma outErr_const (hΔ : 0 < Δ) (hE : 0 < E) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    outErr (amp1 D) Δ E 0 n₀ (fun _ _ => ζ) ≤ orbErr (amp1 D) Δ E 0 n₀ +
      Nch m n₀ * ζ * (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E) := by
  rw [outErr]
  refine add_le_add_right ?_ _
  have h1 : ∀ j : Fin (n₀ + 1), Δ ^ (j : ℕ) ≤ max 1 Δ ^ n₀ := fun j =>
    (pow_le_pow_left₀ hΔ.le (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.mp j.isLt))
  calc _ ≤ ∑ _c : Fin (m + m), ∑ _j : Fin (n₀ + 1), ζ * (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => by gcongr; exact h1 j
    _ = _ := by simp [Nch]; ring

variable {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {e₀ ζ : ℝ} {ψ : EuclideanSpace ℂ (Occ m L)}

lemma ground_weight_unit (hh : HasPar (parity (Fin m)) D.Himp false) (h : D.Bounds Δ E Λ v)
    (hU : Orthonormal ℂ (corb D E U)) (hΦ : OrbIso (corb D E U) Φ)
    (hlow : ∀ φ, e₀ * ‖φ‖ ^ 2 ≤ (⟪φ, op D.Ham φ⟫_ℂ).re) (hψ : op D.Ham ψ = (e₀ : ℂ) • ψ)
    (hψ1 : ‖ψ‖ ≤ 1) (hζ0 : 0 ≤ ζ)
    (hζ : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U a, orbV D E n₀ c⟫_ℂ • corb D E U a‖ ≤ ζ) :
    ‖ψ - op (orbJ Φ * (orbJ Φ)ᴴ) ψ‖ ≤
      orbErr (amp1 D) Δ E 0 n₀ + Nch m n₀ * ζ * (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E) := by
  have hE := h.Δ_pos.trans_le h.Δ_le
  let s := mstep D.Himp hh 0 le_rfl 1 false (by simp [HasPar, sg])
  have hs : HS (fun p => |D.ε p|) (amp1 D) s = HQ D := HS_eq s rfl rfl rfl
  have h1 : op (HQ D) = op D.Ham + ((-D.eb : ℝ) : ℂ) • 1 := by
    rw [HQ, sub_eq_add_neg, ← neg_smul, op, map_add, map_smul, map_one]; push_cast; rfl
  have hL : LowEigenvector (fun p => |D.ε p|) (amp1 D) s Δ E (e₀ - D.eb) (e₀ - D.eb) 0 ψ :=
    { parity := par_parity m
      herm := h.imp_nonneg.1
      on := rfl
      Δ_pos := h.Δ_pos
      Δ_le := h.Δ_le
      gap := h.gap
      band := h.band
      low := fun φ => by rw [hs, h1, form_shift]; linarith [hlow φ]
      eig := by
        rw [hs, h1]
        show op D.Ham ψ + ((-D.eb : ℝ) : ℂ) • ψ = _
        rw [hψ, ← add_smul]; push_cast; rfl
      lam_le := by simp
      κ_nonneg := le_rfl
      κ_le := by linarith [h.Δ_pos]
      norm_le := hψ1 }
  obtain ⟨Φ', h2, u, I, 𝒰, hu, h3, h4, h5, h6⟩ := exists_orbIso_rotation hU
  obtain rfl := hΦ.unique h2
  let S := Submodule.span ℂ (Set.range (corb D E U))
  have h7 := quanta_outside_rotated hL n₀ hu h4 h5 I S (fun k hk => ?_) (ζ := fun _ _ => ζ) ?_
  · have h8 := outErr_const (D := D) (n₀ := n₀) h.Δ_pos hE hζ0
    have h9 : 0 ≤ outErr (amp1 D) Δ E 0 n₀ fun _ _ => ζ := by
      have := h.Δ_pos
      exact add_nonneg (hL.orbErr_nonneg n₀)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    refine le_trans (le_of_sq_le_sq ?_ h9) h8
    rw [orbJ_proj, h6, norm_sub_rotated h4]
    exact (weight_outside_le I _).trans h7
  · rw [Submodule.mem_orthogonal']
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h3 k hk a
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  · intro c j
    set o := orbV D E n₀ (finProdFinEquiv (c, j))
    have hy : ∑ a, ⟪corb D E U a, o⟫_ℂ • corb D E U a ∈ S :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [orb_eq, S.starProjection_minimal]
    refine le_trans ?_ (hζ (finProdFinEquiv (c, j)))
    change _ ≤ ‖o - ((⟨_, hy⟩ : S) : EuclideanSpace ℂ (Fin L))‖
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ _

/-- **Ground states live on the ancilla modes.** If the orbitals `corb D E U` are orthonormal and
    contain the orbitals of the channels up to `ζ`, an eigenvector for the lowest energy lies in the
    range of `orbJ Φ` up to `θ + Nch ζ 4^(n₀+1) max(1,Δ)^n₀ / E`, `θ` the error of `lem:orbitals`. -/
theorem ground_weight (hh : HasPar (parity (Fin m)) D.Himp false) (h : D.Bounds Δ E Λ v)
    (hU : Orthonormal ℂ (corb D E U)) (hΦ : OrbIso (corb D E U) Φ)
    (hlow : ∀ φ, e₀ * ‖φ‖ ^ 2 ≤ (⟪φ, op D.Ham φ⟫_ℂ).re) (hψ : op D.Ham ψ = (e₀ : ℂ) • ψ)
    (hζ0 : 0 ≤ ζ)
    (hζ : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U a, orbV D E n₀ c⟫_ℂ • corb D E U a‖ ≤ ζ) :
    ‖ψ - op (orbJ Φ * (orbJ Φ)ᴴ) ψ‖ ≤
      (orbErr (amp1 D) Δ E 0 n₀ + Nch m n₀ * ζ * (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E)) * ‖ψ‖ := by
  rcases eq_or_ne ψ 0 with rfl | h0
  · simp
  have hn : 0 < ‖ψ‖ := norm_pos_iff.mpr h0
  set a : ℂ := ((‖ψ‖⁻¹ : ℝ) : ℂ) with ha
  have ha1 : ‖a‖ = ‖ψ‖⁻¹ := by rw [ha, Complex.norm_real, norm_inv, norm_norm]
  have h1 : op D.Ham (a • ψ) = (e₀ : ℂ) • a • ψ := by rw [map_smul, hψ, smul_comm]
  have h2 : ‖a • ψ‖ ≤ 1 := by rw [norm_smul, ha1, inv_mul_cancel₀ hn.ne']
  have h3 := ground_weight_unit hh h hU hΦ hlow h1 h2 hζ0 hζ
  rw [map_smul, ← smul_sub, norm_smul, ha1, inv_mul_le_iff₀ hn] at h3
  rwa [mul_comm]

/-! ## With fewer than `K` quanta -/

lemma orbJ_card (hΦ : OrbIso e Φ) {x : Occ m L} {y : Occ m M} (h : orbJ Φ x y ≠ 0) :
    x.2.card = y.2.card := hΦ.card _ _ (right_ne_zero_of_mul h)

lemma sum_kept {A : Type*} [AddCommMonoid A] (K : ℕ) (f : Occ m L → A)
    (hf : ∀ z, ¬ z.2.card < K → f z = 0) : ∑ z : Kept m L K, f z.1 = ∑ z, f z := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Occ m L => z.2.card < K),
    Finset.sum_eq_zero (s := Finset.univ.filter fun z : Occ m L => ¬ z.2.card < K)
      fun z hz => hf z (Finset.mem_filter.mp hz).2, add_zero, ← Finset.sum_subtype_eq_sum_filter,
    Finset.subtype_univ]

/-- The projection keeps the number of quanta. -/
lemma orbK_proj (hΦ : OrbIso e Φ) (K : ℕ) (ψ : EuclideanSpace ℂ (Occ m L)) :
    op (orbK K Φ * (orbK K Φ)ᴴ) (adjoint (embed m L K) ψ) =
      adjoint (embed m L K) (op (orbJ Φ * (orbJ Φ)ᴴ) ψ) := by
  set X := orbJ (m := m) Φ with hX
  have h0 : ∀ (x : Kept m L K) (z : Occ m M), ¬ z.2.card < K → X x.1 z = 0 := fun x z hz => by
    by_contra h
    exact hz (orbJ_card hΦ h ▸ x.2)
  have h1 : ∀ (x : Kept m L K) (y : Occ m L), ¬ y.2.card < K → (X * Xᴴ) x.1 y = 0 := fun x y hy => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_contra h
    have h3 : X y z ≠ 0 := fun h0 => right_ne_zero_of_mul h (by rw [conjTranspose_apply, h0, star_zero])
    exact hy (((orbJ_card hΦ h3).trans (orbJ_card hΦ (left_ne_zero_of_mul h)).symm) ▸ x.2)
  have h2 : ∀ x y : Kept m L K, (orbK (m := m) K Φ * (orbK K Φ)ᴴ :
      Matrix (Kept m L K) (Kept m L K) ℂ) x y = (X * Xᴴ) x.1 y.1 := fun x y => by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_kept K _ fun z hz => by rw [h0 x z hz, zero_mul]]
    rfl
  ext x
  rw [adjoint_embed_apply, ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, mulVec, mulVec, dotProduct,
    dotProduct, ← sum_kept K _ fun z hz => by rw [h1 x z hz, zero_mul]]
  exact Finset.sum_congr rfl fun y _ => by rw [adjoint_embed_apply, h2]

lemma norm_adjoint_embed_le (K : ℕ) (ψ : EuclideanSpace ℂ (Occ m L)) :
    ‖adjoint (embed m L K) ψ‖ ≤ ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Occ m L => z.2.card < K),
    ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  simp only [adjoint_embed_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `ground_weight` for the part of the ground state with fewer than `K` quanta. -/
theorem ground_weight_keep (hh : HasPar (parity (Fin m)) D.Himp false) (h : D.Bounds Δ E Λ v)
    (hU : Orthonormal ℂ (corb D E U)) (hΦ : OrbIso (corb D E U) Φ)
    (hlow : ∀ φ, e₀ * ‖φ‖ ^ 2 ≤ (⟪φ, op D.Ham φ⟫_ℂ).re) (hψ : op D.Ham ψ = (e₀ : ℂ) • ψ)
    (hζ0 : 0 ≤ ζ)
    (hζ : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U a, orbV D E n₀ c⟫_ℂ • corb D E U a‖ ≤ ζ) (K : ℕ) :
    ‖adjoint (embed m L K) ψ - op (orbK K Φ * (orbK K Φ)ᴴ) (adjoint (embed m L K) ψ)‖ ≤
      (orbErr (amp1 D) Δ E 0 n₀ + Nch m n₀ * ζ * (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E)) * ‖ψ‖ := by
  rw [orbK_proj hΦ, ← map_sub]
  exact (norm_adjoint_embed_le K _).trans (ground_weight hh h hU hΦ hlow hψ hζ0 hζ)

end ImpurityComplexity.Quench
