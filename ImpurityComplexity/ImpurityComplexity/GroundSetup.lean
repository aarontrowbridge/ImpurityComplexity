import ImpurityComplexity.GroundOrbitals
import ImpurityComplexity.QuenchError

/-!
# The auxiliary model for the ground state of a gapped continuous bath

The bath quanta of the ground state lie in few orbitals `conj V · ξ^j`. Channel `(c, j)` couples to
the orbital number `j` of channel `c`. Rows of `U` combine these orbitals to `M` orthonormal ones.
The static problem lives on the impurity and `M` ancilla modes (`statH`), with coefficients given by
the matrices `gram` and `emom` of the orbitals. The dynamics starts from a state of impurity and
ancillas and an empty bath: `swapStep` moves the ancilla quanta into the orbitals of the bath, and
`evolStep` evolves the impurity and the bath.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange DiscreteModel ComplexConjugate MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator

variable {m L M n₀ : ℕ}

/-- Number of channels. -/
abbrev Nch (m n₀ : ℕ) : ℕ := (m + m) * (n₀ + 1)

/-- Physical channel and power of `ξ` of a channel. -/
def chp (c : Fin (Nch m n₀)) : Fin (m + m) × Fin (n₀ + 1) := finProdFinEquiv.symm c

/-- The channel of the bare hybridization. -/
def ch0 (n₀ : ℕ) (c : Fin (m + m)) : Fin (Nch m n₀) := finProdFinEquiv (c, 0)

lemma chp_ch0 (c : Fin (m + m)) : chp (ch0 n₀ c) = (c, 0) := finProdFinEquiv.symm_apply_apply _

/-- Particle or hole, and orbital, of a channel. -/
def gch (c : Fin (Nch m n₀)) : Bool × Fin m := chan m (chp c).1

/-- The multipliers `conj ξ^j`, continued from the real axis. -/
noncomputable def gφ (E : ℝ) (c : Fin (Nch m n₀)) (z : ℂ) : ℂ := ((z - Complex.I * E)⁻¹) ^ (chp c).2.val
/-- The continuation of the conjugate multipliers. -/
noncomputable def gφ' (E : ℝ) (c : Fin (Nch m n₀)) (z : ℂ) : ℂ := ((z + Complex.I * E)⁻¹) ^ (chp c).2.val

/-- Amplitudes of the channels in a discrete bath. -/
noncomputable def gamp (D : DiscreteModel m L) (E : ℝ) (n₀ : ℕ) : Fin (Nch m n₀) → Fin L → ℂ :=
  amp D gch fun c x => gφ E c x

/-- The orbital of a channel. -/
noncomputable def orbV (D : DiscreteModel m L) (E : ℝ) (n₀ : ℕ) (c : Fin (Nch m n₀)) :
    EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 fun p => conj (gamp D E n₀ c p)

/-- Overlaps of the orbitals. -/
noncomputable def gram (D : DiscreteModel m L) (E : ℝ) (n₀ : ℕ) :
    Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ :=
  fun c c' => ∑ p, gamp D E n₀ c p * conj (gamp D E n₀ c' p)

/-- Matrix elements of the bath energy between the orbitals. -/
noncomputable def emom (D : DiscreteModel m L) (E : ℝ) (n₀ : ℕ) :
    Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ :=
  fun c c' => ∑ p, ((|D.ε p| : ℝ) : ℂ) * (gamp D E n₀ c p * conj (gamp D E n₀ c' p))

/-- The combined orbitals `e_a = ∑ conj (U a c) v_c`. -/
noncomputable def corb (D : DiscreteModel m L) (E : ℝ) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (a : Fin M) :
    EuclideanSpace ℂ (Fin L) := ∑ c, conj (U a c) • orbV D E n₀ c

/-- The Hamiltonian of impurity and ancilla modes for overlaps `G` and energies `W`. -/
noncomputable def statH (h : IOp m) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ)
    (G W : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ) : Matrix (Occ m M) (Occ m M) ℂ :=
  ext (Fin M) h +
    ∑ c, ((ext (Fin M) (chO m c))ᴴ * bf (parity (Fin m)) (fun c a => (G * Uᴴ) (ch0 n₀ c) a) c +
      (bf (parity (Fin m)) (fun c a => (G * Uᴴ) (ch0 n₀ c) a) c)ᴴ * ext (Fin M) (chO m c)) +
    ∑ a, ∑ b, (U * W * Uᴴ) a b • ((ef (parity (Fin m)) a)ᴴ * ef (parity (Fin m)) b)

/-- Rows of `U` that make the orbitals orthonormal, up to a remainder `ϑ`. -/
structure OrbData {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (U : Matrix (Fin M) (Fin N) ℂ) (ϑ u : ℝ) : Prop where
  orth : U * G * Uᴴ = 1
  rest : ∀ c, ((G - G * Uᴴ * U * G) c c).re ≤ ϑ
  bound : ∀ a c, ‖U a c‖ ≤ u

/-- Parity of impurity and ancilla modes. -/
noncomputable abbrev aP (m M : ℕ) : Matrix (Occ m M) (Occ m M) ℂ := TP (parity (Fin m)) M

lemma aP_par : Par (aP m M) := ⟨TP_sq (par_parity m), TP_herm (par_parity m)⟩

lemma ext_par {A : IOp m} {o : Bool} (h : HasPar (parity (Fin m)) A o) :
    HasPar (aP m M) (ext (Fin M) A) o := by
  rw [HasPar, aP, TP, ext, ← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.mul_one,
    Matrix.one_mul, smul_kronecker]

lemma ef_odd (a : Fin M) : HasPar (aP m M) (ef (parity (Fin m)) a) true := by
  rw [HasPar, TP_ef (par_parity m)]; simp [sg]

/-- The coupling of channel `c` to the ancilla modes. -/
noncomputable def swapO (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (u : ℝ) (c : Fin (Nch m n₀)) :
    Matrix (Occ m M) (Occ m M) ℂ := ∑ a, ((u : ℂ)⁻¹ * conj (U a c)) • ef (parity (Fin m)) a

lemma swapO_odd (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (u : ℝ) (c : Fin (Nch m n₀)) :
    HasPar (aP m M) (swapO U u c) true := by
  rw [HasPar, swapO, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ef_odd a, smul_comm]

/-- Move the quanta of the ancilla modes into the orbitals of the bath, then act with `B`. The bath
    energies are off. `u` rescales the couplings to norm one. -/
noncomputable def swapStep (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) {u : ℝ} (hu : 0 < u)
    (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (B : IOp m) (o : Bool) (hB : HasPar (parity (Fin m)) B o) :
    QStep (aP m M) (Nch m n₀) where
  h := 0
  O := swapO U u
  on := false
  t := Real.pi / 2 * u
  A := ext (Fin M) B
  left := true
  o := o
  h_even := by simp [HasPar]
  O_odd := swapO_odd U u
  O_le c := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖((u : ℂ)⁻¹ * conj (U a c)) • ef (parity (Fin m)) a‖ ≤ ∑ a, u⁻¹ * ‖U a c‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_smul, norm_mul, norm_inv, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg hu.le]
          exact mul_le_of_le_one_right (by positivity) (norm_ef_le norm_parity_le a)
      _ = u⁻¹ * ∑ a, ‖U a c‖ := by rw [Finset.mul_sum]
      _ ≤ u⁻¹ * u := by gcongr; exact hU c
      _ = 1 := inv_mul_cancel₀ hu.ne'
  t_nonneg := by positivity
  A_par := ext_par hB

/-- The impurity operators of the channels during the evolution. -/
noncomputable def evolO (m M n₀ : ℕ) (c : Fin (Nch m n₀)) : Matrix (Occ m M) (Occ m M) ℂ :=
  if (chp c).2 = 0 then ext (Fin M) (chO m (chp c).1) else 0

/-- Evolve impurity and bath for a time `t`, then act with `A`. -/
noncomputable def evolStep (M n₀ : ℕ) (h : IOp m) (hh : HasPar (parity (Fin m)) h false) {t : ℝ}
    (ht : 0 ≤ t) (A : IOp m) (o : Bool) (hA : HasPar (parity (Fin m)) A o) :
    QStep (aP m M) (Nch m n₀) where
  h := ext (Fin M) h
  O := evolO m M n₀
  on := true
  t := t
  A := ext (Fin M) A
  left := true
  o := o
  h_even := ext_par hh
  O_odd c := by
    unfold evolO; split_ifs
    · exact ext_par (chO_odd _)
    · simp [HasPar]
  O_le c := by
    unfold evolO; split_ifs
    · exact (Exchange.norm_ext_le _).trans (chO_le _)
    · simp
  t_nonneg := ht
  A_par := ext_par hA

/-- The phase `(-i)^N` of the ancilla quanta. -/
noncomputable def phase (m M : ℕ) : Matrix (Occ m M) (Occ m M) ℂ :=
  diagonal fun x => (-Complex.I) ^ x.2.card

/-- The auxiliary modes of a rule for the channels with multipliers. -/
noncomputable abbrev ruleG (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (E : ℝ) (n₀ : ℕ) :
    Fam (Lex (Fin q.length × Fin m)) (Nch m n₀) := quenchFam Γ q gch (gφ E) (gφ' E)

/-- **The auxiliary ground-state correlator.** `σ` is a state of the impurity and the ancillas. -/
noncomputable def auxGround (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (E : ℝ) (k : ℕ)
    (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) {u : ℝ} (hu : 0 < u) (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u)
    (h : IOp m) (hh : HasPar (parity (Fin m)) h false) (σ : Matrix (Occ m M) (Occ m M) ℂ)
    (A B : IOp m) {t : ℝ} (ht : 0 ≤ t) : ℂ :=
  ∑ o, ∑ o', qsec (· = 0) (ruleG Γ q E n₀) (((phase m M)ᴴ * σ * phase m M) ⊗ₖ zeroK k)
    [evolStep M n₀ h hh ht (part A o) o (part_par A o), swapStep U hu hU (part B o') o' (part_par B o')]

end ImpurityComplexity.Quench
