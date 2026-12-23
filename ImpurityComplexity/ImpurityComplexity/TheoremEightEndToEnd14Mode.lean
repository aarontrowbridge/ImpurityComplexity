import ImpurityComplexity.TheoremEightFourteenModeReadout
import ImpurityComplexity.TheoremEightCompilationAndBareLink

set_option autoImplicit false

/-!
# Theorem 8: Complete End-to-End 14-Mode Bare Impurity & Green's Function Closure

This module unites:
- `TheoremEightFourteenModeReadout.lean` (14-mode impurity `H_bulk + H_end`, filled `n`-particle
  reservoir Fermi sea, 14-channel disjoint star graph with unhybridized `d_in, d_out`, and actual
  single-particle greater Green's function readout), and
- `TheoremEightCompilationAndBareLink.lean` (exact Bogoliubov Fock-space unitary lift
  `exists_bogoliubov_fock_unitary` and universal `{H, T, T†, CZ}` circuit compiler),

into a single, hypothesis-free end-to-end Theorem 8 closure (`theorem_eight_complete_end_to_end`)
plus explicit strict bath-gap and polynomial gap-ratio bounds (`E / Δ_det = poly(n, |V|)`):

1. **Part 1 — Bare-to-Dressed 14-Mode Bogoliubov Conjugation**:
   Defines `fixedImpurity14Bare u_in u_out impIdx` built strictly from the 14 bare fermionic
   operators `jwAnnihilate (impIdx α)` (`α : Fin 14`), proves `bogoliubov_conj_fixedImpurity14`
   (`U * fixedImpurity14 u_in u_out η * Uᴴ = fixedImpurity14Bare u_in u_out impIdx`), and
   eliminates the arbitrary `U` hypothesis from `theorem_eight_14mode_bqp_green_function_readout`
   by constructing `U` directly from the single-particle eigenbasis `W_sp` via
   `exists_bogoliubov_fock_unitary`.

2. **Part 2 — Universal Circuit Compiler into a Balanced `ValidFourteenModeCircuit`**:
   Compiles ANY universal circuit `V : List (UnivGate n)` over `{H, T, T†, CZ}` into a balanced
   `ValidFourteenModeCircuit n_tot L_circ` with even `n_tot ≤ n + 4 ≤ n + 6`, odd
   `L_circ ≤ 36 * V.length + 120`, all qubits entering and exiting in Bank `A`, automatic 3-step
   and boundary separation (`hthree_step`, `hinit_circ_sep`, `hcirc_uninit_sep`), `|czImbalance| ≤ 1`,
   and exact uncompute diagonal amplitude `1 - 2 * acceptProb V out 0^n`.

3. **Part 3 — Unified End-to-End Theorem 8 + Explicit Gap-Ratio Corollary & Concrete YES Witness**:
   `theorem_eight_complete_end_to_end` takes ONLY `(V, out, Δ_det > 0)` and outputs the complete
   bare star-graph + 14-mode bare impurity Hamiltonian, strict bath gap `Δ_det ≤ |ε p|`,
   polynomial gap ratio `|ε p| / Δ_det ≤ (4*n_tot + 4) * (N^4 + N^6 + 2)`, bare Fermi-sea
   annihilation, polynomial `β, 1/g, T`, and the `±7/30` BQP decision separation directly on the
   actual bare single-particle greater Green's function `G^>_{out,in}(T)`.
   `theorem_eight_complete_yes_witness` instantiates this on `witnessCircuit` (containing all 4
   gates `H, T, T†, CZ`) at `Δ_det = 1`, proving `r ≤ -(7 / 30)` with zero hypotheses.
-/

namespace ImpurityComplexity

open Complex Matrix BigOperators
open scoped Matrix.Norms.L2Operator

/-! ## Part 1: Bare-to-Dressed 14-Mode Bogoliubov Conjugation -/

section BareToDressed14Mode

/-- Abstract 14-mode impurity 3-body interaction (`H_bulk + H_end`) parameterized by arbitrary
    fermionic annihilation operators `d : Fin 14 → Matrix (Fin N → Bool) (Fin N → Bool) ℂ`. -/
noncomputable def fixedImpurity14Of {N : ℕ} (u_in u_out : ℝ)
    (d : Fin 14 → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let d1   := d 0
  let d2   := d 1
  let d3   := d 2
  let d4   := d 3
  let d5   := d 4
  let d6   := d 5
  let d7   := d 6
  let d8   := d 7
  let d9   := d 8
  let d10  := d 9
  let d0   := d 10
  let d0'  := d 11
  let din  := d 12
  let dout := d 13
  let opInit := d1ᴴ * d0 + d0ᴴ * d1 + d2ᴴ * d0' + d0'ᴴ * d2
  let opH  := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (d1ᴴ * d1 - d2ᴴ * d2 + d1ᴴ * d2 + d2ᴴ * d1)
  let opT  := d3ᴴ * d3 + Complex.exp (I * (Real.pi / 4 : ℂ)) • (d4ᴴ * d4)
  let opXf := (d3ᴴ * d1 + d4ᴴ * d2 + d1ᴴ * d3 + d2ᴴ * d4) +
              (d7ᴴ * d1 + d8ᴴ * d2 + d1ᴴ * d7 + d2ᴴ * d8) +
              (d9ᴴ * d3 + d10ᴴ * d4 + d3ᴴ * d9 + d4ᴴ * d10)
  let opCZ := d7ᴴ * d1 * (d9ᴴ * d3 + d10ᴴ * d4) + d8ᴴ * d2 * (d9ᴴ * d3 - d10ᴴ * d4)
  let H_bulk_half := d6ᴴ * d5 * (opInit + opH + opT + opXf + opCZ)
  let H_end_half  := (u_in : ℂ) • (d6ᴴ * din * opInit) + (u_out : ℂ) • (doutᴴ * d5 * opInit)
  (H_bulk_half + H_bulk_halfᴴ) + (H_end_half + H_end_halfᴴ)

/-- Fixed 14-mode bare impurity interaction (`H_bulk + H_end`) built strictly from the 14 bare
    fermionic operators `jwAnnihilate (impIdx α)` (`α : Fin 14`), with zero bath dependence. -/
noncomputable def fixedImpurity14Bare {N : ℕ} (u_in u_out : ℝ) (impIdx : Fin 14 → Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fixedImpurity14Of u_in u_out (fun α => jwAnnihilate (impIdx α))

lemma fixedImpurity14Bare_isHermitian {N : ℕ} (u_in u_out : ℝ) (impIdx : Fin 14 → Fin N) :
    (fixedImpurity14Bare u_in u_out impIdx).IsHermitian := by
  unfold fixedImpurity14Bare fixedImpurity14Of
  dsimp only
  show ((_ + _ᴴ) + (_ + _ᴴ))ᴴ = (_ + _ᴴ) + (_ + _ᴴ)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  abel

lemma bogoliubov_conj_fixedImpurity14Of {N : ℕ} (u_in u_out : ℝ)
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hU2 : Uᴴ * U = 1)
    (d d' : Fin 14 → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hrot : ∀ α : Fin 14, U * d α * Uᴴ = d' α) :
    U * fixedImpurity14Of u_in u_out d * Uᴴ = fixedImpurity14Of u_in u_out d' := by
  have hmul : ∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := fun A B => by
    calc U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hadd : ∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * (A + B) * Uᴴ = U * A * Uᴴ + U * B * Uᴴ := fun A B => by
    rw [Matrix.mul_add, Matrix.add_mul]
  have hsub : ∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * (A - B) * Uᴴ = U * A * Uᴴ - U * B * Uᴴ := fun A B => by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hsmul : ∀ (c : ℂ) (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      U * (c • A) * Uᴴ = c • (U * A * Uᴴ) := fun c A => by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hadj : ∀ A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * Aᴴ * Uᴴ = (U * A * Uᴴ)ᴴ := fun A => by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hhop : ∀ α β : Fin 14,
      U * ((d α)ᴴ * d β) * Uᴴ = (d' α)ᴴ * d' β := fun α β => by
    rw [hmul, hadj, hrot α, hrot β]
  have h4add : ∀ α1 β1 α2 β2 α3 β3 α4 β4 : Fin 14,
      U * ((d α1)ᴴ * d β1 + (d α2)ᴴ * d β2 + (d α3)ᴴ * d β3 + (d α4)ᴴ * d β4) * Uᴴ =
        (d' α1)ᴴ * d' β1 + (d' α2)ᴴ * d' β2 + (d' α3)ᴴ * d' β3 + (d' α4)ᴴ * d' β4 := by
    intros; rw [hadd, hadd, hadd, hhop, hhop, hhop, hhop]
  have hInit :
      U * ((d 0)ᴴ * d 10 + (d 10)ᴴ * d 0 + (d 1)ᴴ * d 11 + (d 11)ᴴ * d 1) * Uᴴ =
        (d' 0)ᴴ * d' 10 + (d' 10)ᴴ * d' 0 + (d' 1)ᴴ * d' 11 + (d' 11)ᴴ * d' 1 :=
    h4add 0 10 10 0 1 11 11 1
  have hH :
      U * (((1 / Real.sqrt 2 : ℝ) : ℂ) •
        ((d 0)ᴴ * d 0 - (d 1)ᴴ * d 1 + (d 0)ᴴ * d 1 + (d 1)ᴴ * d 0)) * Uᴴ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          ((d' 0)ᴴ * d' 0 - (d' 1)ᴴ * d' 1 + (d' 0)ᴴ * d' 1 + (d' 1)ᴴ * d' 0) := by
    rw [hsmul, hadd, hadd, hsub, hhop, hhop, hhop, hhop]
  have hT :
      U * ((d 2)ᴴ * d 2 + Complex.exp (I * (Real.pi / 4 : ℂ)) • ((d 3)ᴴ * d 3)) * Uᴴ =
        (d' 2)ᴴ * d' 2 + Complex.exp (I * (Real.pi / 4 : ℂ)) • ((d' 3)ᴴ * d' 3) := by
    rw [hadd, hsmul, hhop, hhop]
  have hXf :
      U * (((d 2)ᴴ * d 0 + (d 3)ᴴ * d 1 + (d 0)ᴴ * d 2 + (d 1)ᴴ * d 3) +
           ((d 6)ᴴ * d 0 + (d 7)ᴴ * d 1 + (d 0)ᴴ * d 6 + (d 1)ᴴ * d 7) +
           ((d 8)ᴴ * d 2 + (d 9)ᴴ * d 3 + (d 2)ᴴ * d 8 + (d 3)ᴴ * d 9)) * Uᴴ =
        ((d' 2)ᴴ * d' 0 + (d' 3)ᴴ * d' 1 + (d' 0)ᴴ * d' 2 + (d' 1)ᴴ * d' 3) +
        ((d' 6)ᴴ * d' 0 + (d' 7)ᴴ * d' 1 + (d' 0)ᴴ * d' 6 + (d' 1)ᴴ * d' 7) +
        ((d' 8)ᴴ * d' 2 + (d' 9)ᴴ * d' 3 + (d' 2)ᴴ * d' 8 + (d' 3)ᴴ * d' 9) := by
    rw [hadd, hadd, h4add, h4add, h4add]
  have hCZ :
      U * ((d 6)ᴴ * d 0 * ((d 8)ᴴ * d 2 + (d 9)ᴴ * d 3) +
           (d 7)ᴴ * d 1 * ((d 8)ᴴ * d 2 - (d 9)ᴴ * d 3)) * Uᴴ =
        (d' 6)ᴴ * d' 0 * ((d' 8)ᴴ * d' 2 + (d' 9)ᴴ * d' 3) +
        (d' 7)ᴴ * d' 1 * ((d' 8)ᴴ * d' 2 - (d' 9)ᴴ * d' 3) := by
    rw [hadd]
    have h1 : U * ((d 6)ᴴ * d 0 * ((d 8)ᴴ * d 2 + (d 9)ᴴ * d 3)) * Uᴴ =
        (d' 6)ᴴ * d' 0 * ((d' 8)ᴴ * d' 2 + (d' 9)ᴴ * d' 3) := by
      rw [hmul, hhop, hadd, hhop, hhop]
    have h2 : U * ((d 7)ᴴ * d 1 * ((d 8)ᴴ * d 2 - (d 9)ᴴ * d 3)) * Uᴴ =
        (d' 7)ᴴ * d' 1 * ((d' 8)ᴴ * d' 2 - (d' 9)ᴴ * d' 3) := by
      rw [hmul, hhop, hsub, hhop, hhop]
    rw [h1, h2]
  have hBulk :
      U * ((d 5)ᴴ * d 4 *
        (((d 0)ᴴ * d 10 + (d 10)ᴴ * d 0 + (d 1)ᴴ * d 11 + (d 11)ᴴ * d 1) +
         (((1 / Real.sqrt 2 : ℝ) : ℂ) •
           ((d 0)ᴴ * d 0 - (d 1)ᴴ * d 1 + (d 0)ᴴ * d 1 + (d 1)ᴴ * d 0)) +
         ((d 2)ᴴ * d 2 + Complex.exp (I * (Real.pi / 4 : ℂ)) • ((d 3)ᴴ * d 3)) +
         (((d 2)ᴴ * d 0 + (d 3)ᴴ * d 1 + (d 0)ᴴ * d 2 + (d 1)ᴴ * d 3) +
          ((d 6)ᴴ * d 0 + (d 7)ᴴ * d 1 + (d 0)ᴴ * d 6 + (d 1)ᴴ * d 7) +
          ((d 8)ᴴ * d 2 + (d 9)ᴴ * d 3 + (d 2)ᴴ * d 8 + (d 3)ᴴ * d 9)) +
         ((d 6)ᴴ * d 0 * ((d 8)ᴴ * d 2 + (d 9)ᴴ * d 3) +
          (d 7)ᴴ * d 1 * ((d 8)ᴴ * d 2 - (d 9)ᴴ * d 3)))) * Uᴴ =
        (d' 5)ᴴ * d' 4 *
        (((d' 0)ᴴ * d' 10 + (d' 10)ᴴ * d' 0 + (d' 1)ᴴ * d' 11 + (d' 11)ᴴ * d' 1) +
         (((1 / Real.sqrt 2 : ℝ) : ℂ) •
           ((d' 0)ᴴ * d' 0 - (d' 1)ᴴ * d' 1 + (d' 0)ᴴ * d' 1 + (d' 1)ᴴ * d' 0)) +
         ((d' 2)ᴴ * d' 2 + Complex.exp (I * (Real.pi / 4 : ℂ)) • ((d' 3)ᴴ * d' 3)) +
         (((d' 2)ᴴ * d' 0 + (d' 3)ᴴ * d' 1 + (d' 0)ᴴ * d' 2 + (d' 1)ᴴ * d' 3) +
          ((d' 6)ᴴ * d' 0 + (d' 7)ᴴ * d' 1 + (d' 0)ᴴ * d' 6 + (d' 1)ᴴ * d' 7) +
          ((d' 8)ᴴ * d' 2 + (d' 9)ᴴ * d' 3 + (d' 2)ᴴ * d' 8 + (d' 3)ᴴ * d' 9)) +
         ((d' 6)ᴴ * d' 0 * ((d' 8)ᴴ * d' 2 + (d' 9)ᴴ * d' 3) +
          (d' 7)ᴴ * d' 1 * ((d' 8)ᴴ * d' 2 - (d' 9)ᴴ * d' 3))) := by
    rw [hmul, hhop, hadd, hadd, hadd, hadd, hInit, hH, hT, hXf, hCZ]
  have hEnd1 :
      U * ((d 5)ᴴ * d 12 * ((d 0)ᴴ * d 10 + (d 10)ᴴ * d 0 + (d 1)ᴴ * d 11 + (d 11)ᴴ * d 1)) * Uᴴ =
        (d' 5)ᴴ * d' 12 * ((d' 0)ᴴ * d' 10 + (d' 10)ᴴ * d' 0 + (d' 1)ᴴ * d' 11 + (d' 11)ᴴ * d' 1) := by
    rw [hmul, hhop, hInit]
  have hEnd2 :
      U * ((d 13)ᴴ * d 4 * ((d 0)ᴴ * d 10 + (d 10)ᴴ * d 0 + (d 1)ᴴ * d 11 + (d 11)ᴴ * d 1)) * Uᴴ =
        (d' 13)ᴴ * d' 4 * ((d' 0)ᴴ * d' 10 + (d' 10)ᴴ * d' 0 + (d' 1)ᴴ * d' 11 + (d' 11)ᴴ * d' 1) := by
    rw [hmul, hhop, hInit]
  have hEnd :
      U * ((u_in : ℂ) • ((d 5)ᴴ * d 12 * ((d 0)ᴴ * d 10 + (d 10)ᴴ * d 0 + (d 1)ᴴ * d 11 + (d 11)ᴴ * d 1)) +
           (u_out : ℂ) • ((d 13)ᴴ * d 4 * ((d 0)ᴴ * d 10 + (d 10)ᴴ * d 0 + (d 1)ᴴ * d 11 + (d 11)ᴴ * d 1))) * Uᴴ =
        (u_in : ℂ) • ((d' 5)ᴴ * d' 12 * ((d' 0)ᴴ * d' 10 + (d' 10)ᴴ * d' 0 + (d' 1)ᴴ * d' 11 + (d' 11)ᴴ * d' 1)) +
        (u_out : ℂ) • ((d' 13)ᴴ * d' 4 * ((d' 0)ᴴ * d' 10 + (d' 10)ᴴ * d' 0 + (d' 1)ᴴ * d' 11 + (d' 11)ᴴ * d' 1)) := by
    rw [hadd, hsmul, hsmul, hEnd1, hEnd2]
  unfold fixedImpurity14Of
  dsimp only
  rw [hadd, hadd, hadd, hadj, hadj, hBulk, hEnd]

/-- Conjugating `fixedImpurity14 u_in u_out η` by a Fock-space unitary `U` mapping each dressed
    orbital `dressedAnnihilate (η α)` to `jwAnnihilate (impIdx α)` yields literally
    `fixedImpurity14Bare u_in u_out impIdx`. -/
theorem bogoliubov_conj_fixedImpurity14 {N : ℕ} (u_in u_out : ℝ)
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hU2 : Uᴴ * U = 1)
    (η : Fin 14 → Fin N → ℂ) (impIdx : Fin 14 → Fin N)
    (hrot : ∀ α : Fin 14, U * dressedAnnihilate (η α) * Uᴴ = jwAnnihilate (impIdx α)) :
    U * fixedImpurity14 u_in u_out η * Uᴴ = fixedImpurity14Bare u_in u_out impIdx :=
  bogoliubov_conj_fixedImpurity14Of u_in u_out U hU2
    (fun α => dressedAnnihilate (η α)) (fun α => jwAnnihilate (impIdx α)) hrot

set_option maxHeartbeats 600000 in
/-- **Bare-Linked 14-Mode Theorem 8 (Single-Particle Greater Green's Function + Strict Bath Gap)**:
    Eliminates the arbitrary `U` hypothesis from `theorem_eight_14mode_bqp_green_function_readout`
    by constructing the exact Bogoliubov Fock-space unitary `U` from `W_sp` via
    `exists_bogoliubov_fock_unitary`, proving that the true bare Hamiltonian
    `H_bare = quadOp h_quad + (g : ℂ) • fixedImpurity14Bare u_in u_out impIdx` achieves the
    `±7/30` BQP decision gap on the bare single-particle greater Green's function with
    `d_in = jwAnnihilate (impIdx 12)` and `d_out = jwAnnihilate (impIdx 13)`, alongside the
    explicit strict bath gap `Δ_det ≤ |ε p|` and polynomial gap-ratio bound. -/
theorem theorem_eight_14mode_bare_linked_bqp_readout
    {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (p_acc : ℝ)
    (hamp : circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) =
      ((1 - 2 * p_acc : ℝ) : ℂ))
    (hbal : ∀ k : ℕ, 2 * k ≤ L_circ → |czImbalance V.circ k| ≤ 1)
    {Δ_det : ℝ} (hΔ : 0 < Δ_det) :
    let N := modes14 n L_circ
    let M := totalSteps14 n L_circ
    let u_in := uIn14 V.circ
    let u_out := uOut14 V.circ
    ∃ (k : Fin N → ℤ)
      (impIdx : Fin 14 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (β g T : ℝ),
      (∀ j : Fin n, k (resMode14 j) ≤ -1) ∧
      (∀ p : Fin N, (∀ j : Fin n, p ≠ resMode14 j) → 1 ≤ k p) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      (∀ p : Fin N, Δ_det ≤ |ε p|) ∧
      (∀ p : Fin N, |ε p| ≤ (((4 * n + 4 : ℕ) : ℝ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℝ)) * Δ_det) ∧
      (∀ p : Fin N, |ε p| / Δ_det ≤ ((4 * n + 4 : ℕ) : ℝ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℝ)) ∧
      fermiSeaConfig ε = fermiSea14 n L_circ ∧
      (∀ c : Fin N → Bool, c ≠ fermiSea14 n L_circ →
        fermiSeaEnergy ε (fermiSea14 n L_circ) + Δ_det ≤ fermiSeaEnergy ε c) ∧
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = eta14C V.circ α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 14, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      impIdx 12 = mainClkMode14 0 ∧
      (∀ j : Fin N, j ≠ impIdx 12 → h_quad (impIdx 12) j = 0) ∧
      impIdx 13 = mainClkMode14 (Fin.last M) ∧
      (∀ j : Fin N, j ≠ impIdx 13 → h_quad (impIdx 13) j = 0) ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ i : Fin N, U * dressedAnnihilate (fun p => W_sp i p) * Uᴴ = jwAnnihilate i) ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      U * H₀_diag * Uᴴ = quadOp h_quad ∧
      U * fixedImpurity14 u_in u_out (eta14C V.circ) * Uᴴ = fixedImpurity14Bare u_in u_out impIdx ∧
      fixedImpurity14Bare u_in u_out impIdx *ᵥ (U *ᵥ (fockBasisVec (fermiSea14 n L_circ)).ofLp) = 0 ∧
      0 < β ∧ β ≤ ((N : ℝ) + 7) / Δ_det ∧
      1 / effKrawtchoukScale14 V.circ ≤
        4 * ((n + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 4 *
          ((8 * n * (L_circ + 1) + 8 * n + 4 : ℕ) : ℝ) ^ 6 ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = 20 * (2 * B_0 * β + 2 * B_0 / Δ_det +
        (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScale14 V.circ)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScale14 V.circ) ∧
      let H_bare := quadOp h_quad + (g : ℂ) • fixedImpurity14Bare u_in u_out impIdx
      let G_gt_bare :=
        (gibbs H_bare β *
          ((fockEvol H_bare T)ᴴ * jwAnnihilate (impIdx 13) *
            fockEvol H_bare T * (jwAnnihilate (impIdx 12))ᴴ)).trace
      let r := (I ^ M * Complex.exp (I * ((ε (impIdx 12) : ℂ) * (T : ℂ))) * G_gt_bare).re
      |r - (1 - 2 * p_acc)| ≤ 1 / 10 ∧
      (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro N M u_in u_out
  obtain ⟨k, impIdx, W_sp, h_quad, β, g, T,
    hk_neg, hk_pos, hk_bnd, hfs_eq, hgap, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm,
    hWsp_eta, hbb_zero, hii_zero, himp12, hquad12, himp13, hquad13, hW0_ann,
    hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, hT_eq, herr⟩ :=
    theorem_eight_14mode_green_function_closure V hΔ (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) ≤ 1) (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (by simp) (by simp)
  obtain ⟨U, hU1, hU2, _, hU_dressed, hU_dressed_adj, hU_quad⟩ :=
    exists_bogoliubov_fock_unitary W_sp hWsp1 hWsp2
  set ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
  set E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
  set H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
  -- Strict bath gap Δ_det ≤ |ε p| and polynomial upper bound / gap ratio
  have hε_gap : ∀ p : Fin N, Δ_det ≤ |ε p| := by
    intro p
    by_cases hres : ∃ j : Fin n, p = resMode14 j
    · obtain ⟨j, rfl⟩ := hres
      have h1 : (k (resMode14 j) : ℝ) ≤ -1 := by exact_mod_cast hk_neg j
      have hneg : ε (resMode14 j) ≤ -Δ_det := by dsimp only [ε]; nlinarith
      rw [abs_of_neg (by linarith)]; linarith
    · push Not at hres
      have h1 : (1 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hk_pos p hres
      have hpos : Δ_det ≤ ε p := by dsimp only [ε]; nlinarith
      rw [abs_of_pos (lt_of_lt_of_le hΔ hpos)]; exact hpos
  have hε_ub : ∀ p : Fin N,
      |ε p| ≤ (((4 * n + 4 : ℕ) : ℝ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℝ)) * Δ_det := by
    intro p
    have h1 : (|k p| : ℝ) ≤ ((4 * n + 4 : ℕ) : ℝ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℝ) := by
      have hk := hk_bnd p
      have hk_r : ((|k p| : ℤ) : ℝ) ≤ (((4 * n + 4 : ℕ) : ℤ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℤ) : ℝ) := by
        exact_mod_cast hk
      simpa [Int.cast_abs] using hk_r
    dsimp only [ε]
    rw [abs_mul, abs_of_pos hΔ]
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hΔ)
  have hε_ratio : ∀ p : Fin N,
      |ε p| / Δ_det ≤ ((4 * n + 4 : ℕ) : ℝ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℝ) := fun p =>
    (div_le_iff₀ hΔ).mpr (hε_ub p)
  -- Bogoliubov Fock-space conjugation links
  have hH0_link : U * H₀_diag * Uᴴ = quadOp h_quad := by
    rw [hquad_eq]; exact hU_quad ε
  have hU_eta : ∀ α : Fin 14, U * dressedAnnihilate (eta14C V.circ α) * Uᴴ = jwAnnihilate (impIdx α) := by
    intro α
    have hfun : eta14C V.circ α = fun p => W_sp (impIdx α) p :=
      funext fun p => (hWsp_eta α p).symm
    rw [hfun]
    exact hU_dressed (impIdx α)
  have hU_eta_adj : ∀ α : Fin 14,
      U * (dressedAnnihilate (eta14C V.circ α))ᴴ * Uᴴ = (jwAnnihilate (impIdx α))ᴴ := by
    intro α
    have hfun : eta14C V.circ α = fun p => W_sp (impIdx α) p :=
      funext fun p => (hWsp_eta α p).symm
    rw [hfun]
    exact hU_dressed_adj (impIdx α)
  have hImp_link :
      U * fixedImpurity14 u_in u_out (eta14C V.circ) * Uᴴ = fixedImpurity14Bare u_in u_out impIdx :=
    bogoliubov_conj_fixedImpurity14 u_in u_out U hU2 (eta14C V.circ) impIdx hU_eta
  have hBare_ann :
      fixedImpurity14Bare u_in u_out impIdx *ᵥ (U *ᵥ (fockBasisVec (fermiSea14 n L_circ)).ofLp) = 0 := by
    rw [← hImp_link, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        hU2, Matrix.mul_one, ← Matrix.mulVec_mulVec, hW0_ann, Matrix.mulVec_zero]
  -- Parameter bounds (matching theorem_eight_14mode_bqp_green_function_readout)
  have hlog10 : Real.log (1 / (1 / 10 : ℝ)) ≤ 3 := by
    rw [one_div_one_div, Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have he3 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
    rw [← Real.exp_natCast_mul] at he3; norm_num at he3 ⊢; linarith
  have hβ_le' : β ≤ ((N : ℝ) + 7) / Δ_det :=
    le_trans hβ_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hΔ))
  have hinv_g' : 1 / g = 20 * (2 * (2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)) * β +
      2 * (2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)) / Δ_det +
      (3 * Real.pi / 2) * (2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)) ^ 2 /
        (Δ_det * effKrawtchoukScale14 V.circ)) := by
    rw [hinv_g]; ring
  have hpoly := effKrawtchoukScale14_inv_poly_of_balanced V hbal
  have hquad12' : ∀ j : Fin N, j ≠ impIdx 12 → h_quad (impIdx 12) j = 0 := by
    rw [himp12]; exact hquad12
  have hquad13' : ∀ j : Fin N, j ≠ impIdx 13 → h_quad (impIdx 13) j = 0 := by
    rw [himp13]; exact hquad13
  refine ⟨k, impIdx, W_sp, h_quad, U, β, g, T,
    hk_neg, hk_pos, hε_gap, hε_ub, hε_ratio, hfs_eq, hgap,
    himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero,
    himp12, hquad12', himp13, hquad13',
    hU1, hU2, hU_dressed, hH0_link, hImp_link, hBare_ann,
    hβ_pos, hβ_le', hpoly, hg_pos, hinv_g', hT_pos, hT_eq, ?_⟩
  intro H_bare G_gt_bare r
  dsimp only at herr
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at herr
  rw [hamp] at herr
  -- Transport dressed Green's function at U = 1 to bare Green's function via unitary invariance of trace
  have hH_conj :
      H_bare = U * (H₀_diag + (g : ℂ) • fixedImpurity14 u_in u_out (eta14C V.circ)) * Uᴴ := by
    dsimp only [H_bare]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hH0_link, hImp_link]
  have hG_eq :
      G_gt_bare =
        (gibbs (H₀_diag + (g : ℂ) • fixedImpurity14 u_in u_out (eta14C V.circ)) β *
          ((fockEvol (H₀_diag + (g : ℂ) • fixedImpurity14 u_in u_out (eta14C V.circ)) T)ᴴ *
            dressedAnnihilate (eta14C V.circ 13) *
            fockEvol (H₀_diag + (g : ℂ) • fixedImpurity14 u_in u_out (eta14C V.circ)) T *
            (dressedAnnihilate (eta14C V.circ 12))ᴴ)).trace := by
    dsimp only [G_gt_bare]
    rw [hH_conj, ← hU_eta 13, ← hU_eta_adj 12]
    exact gibbs_correlator_unitary_conj U _ _ _ hU1 hU2 β T
  set E_a0 : ℝ := ε (mainClkMode14 0)
  set ph : ℂ := I ^ M * Complex.exp (I * ((E_a0 : ℂ) * (T : ℂ)))
  have hph_norm : ‖ph‖ = 1 := by
    dsimp only [ph]
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have : I * ((E_a0 : ℂ) * (T : ℂ)) = ((E_a0 * T : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hph_cancel : ph * (Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) * (-I) ^ M) = 1 := by
    dsimp only [ph]
    have hI : I ^ M * (-I) ^ M = 1 := by rw [← mul_pow]; norm_num
    have hexp : Complex.exp (I * ((E_a0 : ℂ) * (T : ℂ))) *
        Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc I ^ M * Complex.exp (I * ((E_a0 : ℂ) * (T : ℂ))) *
          (Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) * (-I) ^ M)
        = (I ^ M * (-I) ^ M) *
          (Complex.exp (I * ((E_a0 : ℂ) * (T : ℂ))) *
           Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ))))) := by ring
      _ = 1 := by rw [hI, hexp, mul_one]
  have hre_err : |r - (1 - 2 * p_acc)| ≤ 1 / 10 := by
    have hr_eq : r = (ph * G_gt_bare).re := by
      dsimp only [r, ph, E_a0, ε]; rw [himp12]
    have h1 : ph * G_gt_bare - ((1 - 2 * p_acc : ℝ) : ℂ) =
        ph * (G_gt_bare - Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) *
          (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)) := by
      rw [mul_sub, ← mul_assoc, hph_cancel, one_mul]
    have h2 : |r - (1 - 2 * p_acc)| = |(ph * G_gt_bare - ((1 - 2 * p_acc : ℝ) : ℂ)).re| := by
      simp [hr_eq]
    rw [h2]
    calc |(ph * G_gt_bare - ((1 - 2 * p_acc : ℝ) : ℂ)).re|
        ≤ ‖ph * G_gt_bare - ((1 - 2 * p_acc : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖ph‖ * ‖G_gt_bare - Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) *
            (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖ := by rw [h1, norm_mul]
      _ ≤ 1 / 10 := by rw [hph_norm, one_mul, hG_eq]; exact herr
  have habs := abs_le.mp hre_err
  exact ⟨hre_err, fun hp => by linarith, fun hp => by linarith⟩

end BareToDressed14Mode


/-! ## Part 2: Universal Circuit Compiler into a Balanced `ValidFourteenModeCircuit` -/

section CompilerIntoValidFourteenModeCircuit

/-- Padded logical qubit count `m ≥ n` chosen so `m + 3` is always even and `≥ 4`. -/
def padLogicalN (n : ℕ) : ℕ :=
  if n % 2 = 0 then n + 1 else n

/-- Total physical qubit count `n_tot = padLogicalN n + 3` (always even, `4 ≤ n_tot ≤ n + 4`). -/
def compiled14Qubits (n : ℕ) : ℕ :=
  padLogicalN n + 3

lemma padLogicalN_ge (n : ℕ) : n ≤ padLogicalN n := by
  unfold padLogicalN; split_ifs <;> omega

lemma compiled14Qubits_pos (n : ℕ) : 0 < compiled14Qubits n := by
  unfold compiled14Qubits padLogicalN; split_ifs <;> omega

lemma compiled14Qubits_even (n : ℕ) : compiled14Qubits n % 2 = 0 := by
  unfold compiled14Qubits padLogicalN; split_ifs <;> omega

lemma compiled14Qubits_le (n : ℕ) : compiled14Qubits n ≤ n + 6 := by
  unfold compiled14Qubits padLogicalN; split_ifs <;> omega

/-- Embed qubit index `Fin n → Fin m` when `n ≤ m`. -/
def embedQ {n m : ℕ} (hnm : n ≤ m) (j : Fin n) : Fin m :=
  ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩

lemma embedQ_inj {n m : ℕ} (hnm : n ≤ m) {j k : Fin n} (h : embedQ hnm j = embedQ hnm k) :
    j = k := by
  apply Fin.ext; have := congrArg Fin.val h; simpa [embedQ] using this

/-- Embed a universal gate `UnivGate n → UnivGate m` when `n ≤ m`. -/
def embedGate {n m : ℕ} (hnm : n ≤ m) : UnivGate n → UnivGate m
  | .H j => .H (embedQ hnm j)
  | .T j => .T (embedQ hnm j)
  | .Tdg j => .Tdg (embedQ hnm j)
  | .CZ j k hne => .CZ (embedQ hnm j) (embedQ hnm k) (fun h => hne (embedQ_inj hnm h))

/-- Restrict a basis bitstring `Fin m → Bool` to its `Fin n` prefix. -/
def restrictEmbed {n m : ℕ} (hnm : n ≤ m) (x : Fin m → Bool) : Fin n → Bool :=
  fun j => x (embedQ hnm j)

private lemma eq_iff_tail_and_restrictEmbed {n m : ℕ} (hnm : n ≤ m) (y x : Fin m → Bool) :
    y = x ↔ (∀ q : Fin m, n ≤ q.val → y q = x q) ∧ restrictEmbed hnm y = restrictEmbed hnm x := by
  constructor
  · intro h; subst h; exact ⟨fun _ _ => rfl, rfl⟩
  · rintro ⟨htail, hres⟩
    funext q
    by_cases hlt : q.val < n
    · exact congrFun hres ⟨q.val, hlt⟩
    · exact htail q (by omega)

private lemma univGateMat_embed {n m : ℕ} (hnm : n ≤ m) (g : UnivGate n) (y x : Fin m → Bool) :
    univGateMat (embedGate hnm g) y x =
      if (∀ q : Fin m, n ≤ q.val → y q = x q) then
        univGateMat g (restrictEmbed hnm y) (restrictEmbed hnm x)
      else 0 := by
  cases g with
  | H j =>
    simp only [embedGate, univGateMat, bankedGateMat, Matrix.of_apply]
    have hiff :
        (∀ q : Fin m, q ≠ embedQ hnm j → y q = x q) ↔
        ((∀ q : Fin m, n ≤ q.val → y q = x q) ∧
         (∀ q : Fin n, q ≠ j → restrictEmbed hnm y q = restrictEmbed hnm x q)) := by
      constructor
      · intro h
        refine ⟨fun q hq => h q (fun heq => by
          have := congrArg Fin.val heq; dsimp [embedQ] at this; omega),
          fun q hq => h (embedQ hnm q) (fun heq => hq (embedQ_inj hnm heq))⟩
      · rintro ⟨htail, hlog⟩ q hq
        by_cases hlt : q.val < n
        · have hqeq : q = embedQ hnm ⟨q.val, hlt⟩ := Fin.ext rfl
          rw [hqeq]
          exact hlog ⟨q.val, hlt⟩ (fun heq => hq (by rw [hqeq, heq]))
        · exact htail q (by omega)
    by_cases htail : ∀ q : Fin m, n ≤ q.val → y q = x q
    · rw [ite_eq_left htail]
      by_cases hlog : ∀ q : Fin n, q ≠ j → restrictEmbed hnm y q = restrictEmbed hnm x q
      · rw [ite_eq_left (hiff.mpr ⟨htail, hlog⟩), ite_eq_left hlog]; rfl
      · rw [ite_eq_right (fun h => hlog (hiff.mp h).2), ite_eq_right hlog]
    · rw [ite_eq_right htail, ite_eq_right (fun h => htail (hiff.mp h).1)]
  | T j =>
    simp only [embedGate, univGateMat, bankedGateMat, Matrix.diagonal_apply]
    by_cases htail : ∀ q : Fin m, n ≤ q.val → y q = x q
    · rw [ite_eq_left htail]
      by_cases hlog : restrictEmbed hnm y = restrictEmbed hnm x
      · rw [ite_eq_left ((eq_iff_tail_and_restrictEmbed hnm y x).mpr ⟨htail, hlog⟩),
            ite_eq_left hlog]; rfl
      · rw [ite_eq_right (fun h => hlog ((eq_iff_tail_and_restrictEmbed hnm y x).mp h).2),
            ite_eq_right hlog]
    · rw [ite_eq_right htail,
          ite_eq_right (fun h => htail ((eq_iff_tail_and_restrictEmbed hnm y x).mp h).1)]
  | Tdg j =>
    simp only [embedGate, univGateMat, bankedGateMat, Matrix.diagonal_apply]
    by_cases htail : ∀ q : Fin m, n ≤ q.val → y q = x q
    · rw [ite_eq_left htail]
      by_cases hlog : restrictEmbed hnm y = restrictEmbed hnm x
      · rw [ite_eq_left ((eq_iff_tail_and_restrictEmbed hnm y x).mpr ⟨htail, hlog⟩),
            ite_eq_left hlog]; rfl
      · rw [ite_eq_right (fun h => hlog ((eq_iff_tail_and_restrictEmbed hnm y x).mp h).2),
            ite_eq_right hlog]
    · rw [ite_eq_right htail,
          ite_eq_right (fun h => htail ((eq_iff_tail_and_restrictEmbed hnm y x).mp h).1)]
  | CZ j k hne =>
    simp only [embedGate, univGateMat, bankedGateMat, Matrix.diagonal_apply]
    by_cases htail : ∀ q : Fin m, n ≤ q.val → y q = x q
    · rw [ite_eq_left htail]
      by_cases hlog : restrictEmbed hnm y = restrictEmbed hnm x
      · rw [ite_eq_left ((eq_iff_tail_and_restrictEmbed hnm y x).mpr ⟨htail, hlog⟩),
            ite_eq_left hlog]; rfl
      · rw [ite_eq_right (fun h => hlog ((eq_iff_tail_and_restrictEmbed hnm y x).mp h).2),
            ite_eq_right hlog]
    · rw [ite_eq_right htail,
          ite_eq_right (fun h => htail ((eq_iff_tail_and_restrictEmbed hnm y x).mp h).1)]

lemma univCircuitMat_map_embed {n m : ℕ} (hnm : n ≤ m) (V : List (UnivGate n))
    (y x : Fin m → Bool) :
    univCircuitMat (V.map (embedGate hnm)) y x =
      if (∀ q : Fin m, n ≤ q.val → y q = x q) then
        univCircuitMat V (restrictEmbed hnm y) (restrictEmbed hnm x)
      else 0 := by
  induction V generalizing y x with
  | nil =>
    simp only [List.map_nil, univCircuitMat, Matrix.one_apply]
    by_cases htail : ∀ q : Fin m, n ≤ q.val → y q = x q
    · rw [ite_eq_left htail]
      by_cases hlog : restrictEmbed hnm y = restrictEmbed hnm x
      · rw [ite_eq_left ((eq_iff_tail_and_restrictEmbed hnm y x).mpr ⟨htail, hlog⟩),
            ite_eq_left hlog]
      · rw [ite_eq_right (fun h => hlog ((eq_iff_tail_and_restrictEmbed hnm y x).mp h).2),
            ite_eq_right hlog]
    · rw [ite_eq_right htail,
          ite_eq_right (fun h => htail ((eq_iff_tail_and_restrictEmbed hnm y x).mp h).1)]
  | cons g gs ih =>
    simp only [List.map_cons, univCircuitMat, Matrix.mul_apply]
    simp_rw [ih, univGateMat_embed]
    by_cases htail : ∀ q : Fin m, n ≤ q.val → y q = x q
    · rw [ite_eq_left htail]
      let liftWith : (Fin n → Bool) → (Fin m → Bool) := fun z q =>
        if h : q.val < n then z ⟨q.val, h⟩ else x q
      let S : Finset (Fin m → Bool) :=
        Finset.univ.filter fun z => ∀ q : Fin m, n ≤ q.val → z q = x q
      have hfilt :
          ∑ z : Fin m → Bool,
            (if (∀ q : Fin m, n ≤ q.val → y q = z q) then
              univCircuitMat gs (restrictEmbed hnm y) (restrictEmbed hnm z) else 0) *
            (if (∀ q : Fin m, n ≤ q.val → z q = x q) then
              univGateMat g (restrictEmbed hnm z) (restrictEmbed hnm x) else 0) =
          ∑ z ∈ S,
            univCircuitMat gs (restrictEmbed hnm y) (restrictEmbed hnm z) *
              univGateMat g (restrictEmbed hnm z) (restrictEmbed hnm x) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun z hz => ?_
          have hzx := (Finset.mem_filter.mp hz).2
          have hyz : ∀ q : Fin m, n ≤ q.val → y q = z q :=
            fun q hq => (htail q hq).trans (hzx q hq).symm
          rw [ite_eq_left hyz, ite_eq_left hzx]
        · intro z _ hz
          have hnot : ¬(∀ q : Fin m, n ≤ q.val → z q = x q) :=
            fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
          simp [hnot]
      rw [hfilt]
      symm
      refine Finset.sum_nbij' liftWith (restrictEmbed hnm)
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => by
          have hnot : ¬ q.val < n := by omega
          simp [liftWith, hnot]⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun w _ => by funext q; simp [restrictEmbed, liftWith, embedQ, q.isLt])
        (fun z hz => by
          have hzx := (Finset.mem_filter.mp hz).2
          funext q
          by_cases hlt : q.val < n
          · simp [liftWith, hlt, restrictEmbed, embedQ]
          · simpa [liftWith, hlt] using (hzx q (by omega)).symm)
        (fun w _ => by
          have hrl : restrictEmbed hnm (liftWith w) = w := by
            funext q; simp [restrictEmbed, liftWith, embedQ, q.isLt]
          rw [hrl])
    · rw [ite_eq_right htail]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : ∀ q : Fin m, n ≤ q.val → z q = x q
      · have hyz : ¬(∀ q : Fin m, n ≤ q.val → y q = z q) :=
          fun h => htail fun q hq => (h q hq).trans (hzx q hq)
        simp [hyz]
      · simp [hzx]

lemma univCircuitMat_map_embed_zero {n m : ℕ} (hnm : n ≤ m) (V : List (UnivGate n)) :
    univCircuitMat (V.map (embedGate hnm)) (fun _ => false) (fun _ => false) =
      univCircuitMat V (fun _ => false) (fun _ => false) := by
  rw [univCircuitMat_map_embed]
  simp only [implies_true, ↓reduceIte]
  rfl

/-- Append at most one `SlotPair` to return `anc0 m` to Bank `A` if needed (identity on `|0⟩`). -/
def compileBlocksReturnA {m : ℕ} (W : List (UnivGate m)) : List (SlotPair m) :=
  let res := compileBlocks false false W
  if res.2.1 then res.1 ++ [(.T (anc0 m), .Xfer (anc0 m) .B .A)] else res.1

lemma compileBlocksReturnA_spec {m : ℕ} (W : List (UnivGate m)) :
    let bs := compileBlocksReturnA W
    bs.length ≤ 3 * W.length + 1 ∧
    BlockListValid (restBank m false) bs ∧
    blockListFinalBank (restBank m false) bs = restBank m false ∧
    BlockListBal 0 bs ∧
    blockListMat bs (fun _ => false) (fun _ => false) =
      univCircuitMat (W.map liftUnivGate) (fun _ => false) (fun _ => false) := by
  have hspec := compileBlocks_spec false false W
  set res := compileBlocks false false W
  rcases hspec with ⟨hlen, hval, hfin, hmat, hbal, hdel⟩
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hbal hdel
  unfold compileBlocksReturnA
  dsimp only
  cases ha0 : res.2.1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ha0] at hfin
    refine ⟨by dsimp only [res] at hlen; omega, hval, hfin, hbal, by rw [hmat]⟩
  | true =>
    simp only [↓reduceIte]
    rw [ha0] at hfin
    let fix : SlotPair m := (.T (anc0 m), .Xfer (anc0 m) .B .A)
    have hfix_next : pairNextBank fix (restBank m true) = restBank m false := by
      funext q
      by_cases hq : q = anc0 m
      · subst hq; simp [pairNextBank, fix, BankedGate.nextBank, restBank]
      · simp [pairNextBank, fix, BankedGate.nextBank, restBank, hq]
    have hfix_valid : BlockListValid (restBank m true) [fix] := by
      refine ⟨?_, ?_⟩
      · refine ⟨by simp [restBank, (anc0_ne_anc1 m).symm],
          by simp [restBank, (anc0_ne_anc2 m).symm],
          by simp [fix, BankedGate.actsOn, (anc0_ne_anc1 m).symm],
          by simp [fix, BankedGate.actsOn, (anc0_ne_anc2 m).symm],
          by simp [fix, BankedGate.actsOn, (anc0_ne_anc1 m).symm],
          by simp [fix, BankedGate.actsOn, (anc0_ne_anc2 m).symm],
          ⟨anc0 m, by simp [anc0], by simp [fix, BankedGate.actsOn]⟩,
          ⟨anc0 m, by simp [anc0], by simp [fix, BankedGate.actsOn]⟩,
          by simp [fix, BankedGate.validAt, restBank],
          ⟨by simp [fix, BankedGate.nextBank], by simp [validXfer]⟩⟩
      · rw [hfix_next]
        exact ⟨by simp [restBank, (anc0_ne_anc1 m).symm], by simp [restBank, (anc0_ne_anc2 m).symm]⟩
    have hfix_bal : BlockListBal (0 + blockListDelta res.1) [fix] := by
      rw [zero_add, hdel]
      cases res.2.2 <;> simp [BlockListBal, fix, isCZStep]
    have hmat_eq :
        blockListMat (res.1 ++ [fix]) (fun _ => false) (fun _ => false) =
          univCircuitMat (W.map liftUnivGate) (fun _ => false) (fun _ => false) := by
      rw [blockListMat_append, blockListMat, blockListMat, Matrix.one_mul, hmat]
      simp only [fix, bankedGateMat, Matrix.one_mul, Matrix.diagonal_mul]
      simp
    refine ⟨by dsimp only [res] at hlen; simp; omega,
      blockListValid_append hval (by rw [hfin]; exact hfix_valid),
      by rw [blockListFinalBank_append, hfin, blockListFinalBank, hfix_next, blockListFinalBank],
      blockListBal_append hbal hfix_bal,
      hmat_eq⟩

/-- 9-step ancilla-interleaved odd-length identity tail on `(anc0, anc1, anc2)` starting and ending
    in Bank `A`, with period-3 distinct qubit sequence `(anc0, anc1, anc2)` and zero `CZ` steps. -/
def tail9Gate (m : ℕ) : Fin 9 → BankedGate (m + 3)
  | ⟨0, _⟩ => BankedGate.Xfer (anc0 m) .A .B
  | ⟨1, _⟩ => BankedGate.Xfer (anc1 m) .A .B
  | ⟨2, _⟩ => BankedGate.Xfer (anc2 m) .A .B
  | ⟨3, _⟩ => BankedGate.T (anc0 m)
  | ⟨4, _⟩ => BankedGate.T (anc1 m)
  | ⟨5, _⟩ => BankedGate.T (anc2 m)
  | ⟨6, _⟩ => BankedGate.Xfer (anc0 m) .B .A
  | ⟨7, _⟩ => BankedGate.Xfer (anc1 m) .B .A
  | ⟨8, _⟩ => BankedGate.Xfer (anc2 m) .B .A

/-- Concatenate `expandBlocks bs` (`6 * bs.length` steps) with the 9-step odd-length ancilla tail. -/
def expandBlocksTail {m : ℕ} (bs : List (SlotPair m)) (r : Fin (6 * bs.length + 9)) :
    BankedGate (m + 3) :=
  if h : r.val < 6 * bs.length then
    expandBlocks bs ⟨r.val, h⟩
  else
    tail9Gate m ⟨r.val - 6 * bs.length, by omega⟩

private lemma computeBank_expandBlocksTail_prefix {m : ℕ} (initBank : Fin (m + 3) → QBank)
    (bs : List (SlotPair m)) (r : ℕ) (hr : r ≤ 6 * bs.length) :
    computeBank initBank (expandBlocksTail bs) r = computeBank initBank (expandBlocks bs) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hr' : r < 6 * bs.length := by omega
    funext q
    simp only [computeBank, dite_eq_left hr', dite_eq_left (show r < 6 * bs.length + 9 by omega)]
    rw [ih (by omega)]
    simp [expandBlocksTail, hr']

private lemma computeGenVal_expandBlocksTail_prefix {m : ℕ}
    (bs : List (SlotPair m)) (r : ℕ) (hr : r ≤ 6 * bs.length) :
    computeGenVal (expandBlocksTail bs) r = computeGenVal (expandBlocks bs) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hr' : r < 6 * bs.length := by omega
    funext q
    simp only [computeGenVal, dite_eq_left hr', dite_eq_left (show r < 6 * bs.length + 9 by omega)]
    rw [ih (by omega)]
    simp [expandBlocksTail, hr']

private lemma expandBlocksTail_bank_valid_fin {m : ℕ} (bs : List (SlotPair m))
    (hvalid : BlockListValid (restBank m false) bs)
    (hfin : blockListFinalBank (restBank m false) bs = restBank m false) :
    (∀ r : Fin (6 * bs.length + 9),
      (expandBlocksTail bs r).validAt (r.val % 2 == 0)
        (computeBank (restBank m false) (expandBlocksTail bs) r.val)) ∧
    computeBank (restBank m false) (expandBlocksTail bs) (6 * bs.length + 9) = fun _ => QBank.A := by
  have hpre := expandBlocks_bank_and_valid (restBank m false) bs hvalid
  set L0 := 6 * bs.length
  set steps := expandBlocksTail bs
  have hrestA : restBank m false = fun _ => QBank.A := by
    funext q; simp [restBank]
  have hbk0 : computeBank (restBank m false) steps L0 = fun _ => QBank.A := by
    rw [computeBank_expandBlocksTail_prefix _ bs L0 le_rfl]
    have hb := hpre.1 bs.length le_rfl
    rw [List.take_length, hfin] at hb
    rw [hb, hrestA]
  have htail_step : ∀ k : Fin 9,
      steps ⟨L0 + k.val, by omega⟩ = tail9Gate m k := fun k => by
    simp [steps, expandBlocksTail, L0]
  -- Explicit bank maps across the 9 tail steps
  let bk1 : Fin (m + 3) → QBank := fun q => if q = anc0 m then .B else .A
  let bk2 : Fin (m + 3) → QBank := fun q => if q = anc1 m then .B else bk1 q
  let bk3 : Fin (m + 3) → QBank := fun q => if q = anc2 m then .B else bk2 q
  let bk7 : Fin (m + 3) → QBank := fun q => if q = anc0 m then .A else bk3 q
  let bk8 : Fin (m + 3) → QBank := fun q => if q = anc1 m then .A else bk7 q
  have hbk1 : computeBank (restBank m false) steps (L0 + 1) = bk1 := by
    funext q; rw [computeBank, dite_eq_left (by omega), hbk0]
    have hs : steps ⟨L0, by omega⟩ = BankedGate.Xfer (anc0 m) .A .B := htail_step ⟨0, by omega⟩
    rw [hs]; rfl
  have hbk2 : computeBank (restBank m false) steps (L0 + 2) = bk2 := by
    funext q; change computeBank (restBank m false) steps ((L0 + 1) + 1) q = bk2 q
    rw [computeBank, dite_eq_left (by omega), hbk1]
    have hs : steps ⟨L0 + 1, by omega⟩ = BankedGate.Xfer (anc1 m) .A .B := htail_step ⟨1, by omega⟩
    rw [hs]; rfl
  have hbk3 : computeBank (restBank m false) steps (L0 + 3) = bk3 := by
    funext q; change computeBank (restBank m false) steps ((L0 + 2) + 1) q = bk3 q
    rw [computeBank, dite_eq_left (by omega), hbk2]
    have hs : steps ⟨L0 + 2, by omega⟩ = BankedGate.Xfer (anc2 m) .A .B := htail_step ⟨2, by omega⟩
    rw [hs]; rfl
  have hbk4 : computeBank (restBank m false) steps (L0 + 4) = bk3 := by
    funext q; change computeBank (restBank m false) steps ((L0 + 3) + 1) q = bk3 q
    rw [computeBank, dite_eq_left (by omega), hbk3]
    have hs : steps ⟨L0 + 3, by omega⟩ = BankedGate.T (anc0 m) := htail_step ⟨3, by omega⟩
    rw [hs]; by_cases hq : q = anc0 m
    · subst hq; simp [BankedGate.nextBank, bk3, bk2, bk1, anc0_ne_anc1 m, anc0_ne_anc2 m]
    · simp [BankedGate.nextBank, hq]
  have hbk5 : computeBank (restBank m false) steps (L0 + 5) = bk3 := by
    funext q; change computeBank (restBank m false) steps ((L0 + 4) + 1) q = bk3 q
    rw [computeBank, dite_eq_left (by omega), hbk4]
    have hs : steps ⟨L0 + 4, by omega⟩ = BankedGate.T (anc1 m) := htail_step ⟨4, by omega⟩
    rw [hs]; by_cases hq : q = anc1 m
    · subst hq; simp [BankedGate.nextBank, bk3, bk2, anc1_ne_anc2 m]
    · simp [BankedGate.nextBank, hq]
  have hbk6 : computeBank (restBank m false) steps (L0 + 6) = bk3 := by
    funext q; change computeBank (restBank m false) steps ((L0 + 5) + 1) q = bk3 q
    rw [computeBank, dite_eq_left (by omega), hbk5]
    have hs : steps ⟨L0 + 5, by omega⟩ = BankedGate.T (anc2 m) := htail_step ⟨5, by omega⟩
    rw [hs]; by_cases hq : q = anc2 m
    · subst hq; simp [BankedGate.nextBank, bk3]
    · simp [BankedGate.nextBank, hq]
  have hbk7 : computeBank (restBank m false) steps (L0 + 7) = bk7 := by
    funext q; change computeBank (restBank m false) steps ((L0 + 6) + 1) q = bk7 q
    rw [computeBank, dite_eq_left (by omega), hbk6]
    have hs : steps ⟨L0 + 6, by omega⟩ = BankedGate.Xfer (anc0 m) .B .A := htail_step ⟨6, by omega⟩
    rw [hs]; rfl
  have hbk8 : computeBank (restBank m false) steps (L0 + 8) = bk8 := by
    funext q; change computeBank (restBank m false) steps ((L0 + 7) + 1) q = bk8 q
    rw [computeBank, dite_eq_left (by omega), hbk7]
    have hs : steps ⟨L0 + 7, by omega⟩ = BankedGate.Xfer (anc1 m) .B .A := htail_step ⟨7, by omega⟩
    rw [hs]; rfl
  have hbk9 : computeBank (restBank m false) steps (L0 + 9) = fun _ => QBank.A := by
    funext q; change computeBank (restBank m false) steps ((L0 + 8) + 1) q = QBank.A
    rw [computeBank, dite_eq_left (by omega), hbk8]
    have hs : steps ⟨L0 + 8, by omega⟩ = BankedGate.Xfer (anc2 m) .B .A := htail_step ⟨8, by omega⟩
    rw [hs]
    simp only [BankedGate.nextBank, bk8, bk7, bk3, bk2, bk1]
    split_ifs <;> rfl
  refine ⟨fun r => ?_, hbk9⟩
  by_cases hlt : r.val < L0
  · rw [computeBank_expandBlocksTail_prefix _ bs r.val (le_of_lt hlt)]
    have hs : steps r = expandBlocks bs ⟨r.val, hlt⟩ := by
      simp [steps, expandBlocksTail, L0, hlt]
    rw [hs]
    exact hpre.2 ⟨r.val, hlt⟩
  · have htail_val : ∀ k : Fin 9,
        (tail9Gate m k).validAt ((L0 + k.val) % 2 == 0)
          (computeBank (restBank m false) steps (L0 + k.val)) := by
      intro k
      fin_cases k
      · dsimp only; rw [add_zero, hbk0]; exact ⟨rfl, by simp [validXfer]⟩
      · dsimp only; rw [hbk1]; exact ⟨by simp [bk1, (anc0_ne_anc1 m).symm], by simp [validXfer]⟩
      · dsimp only; rw [hbk2]; exact ⟨by simp [bk2, bk1, (anc1_ne_anc2 m).symm, (anc0_ne_anc2 m).symm], by simp [validXfer]⟩
      · dsimp only; rw [hbk3]; simp [tail9Gate, BankedGate.validAt, bk3, bk2, bk1, anc0_ne_anc1 m, anc0_ne_anc2 m]
      · dsimp only; rw [hbk4]; simp [tail9Gate, BankedGate.validAt, bk3, bk2, anc1_ne_anc2 m]
      · dsimp only; rw [hbk5]; simp [tail9Gate, BankedGate.validAt, bk3]
      · dsimp only; rw [hbk6]; exact ⟨by simp [bk3, bk2, bk1, anc0_ne_anc1 m, anc0_ne_anc2 m], by simp [validXfer]⟩
      · dsimp only; rw [hbk7]; exact ⟨by simp [bk7, bk3, bk2, (anc0_ne_anc1 m).symm, anc1_ne_anc2 m], by simp [validXfer]⟩
      · dsimp only; rw [hbk8]; exact ⟨by simp [bk8, bk7, bk3, (anc1_ne_anc2 m).symm, (anc0_ne_anc2 m).symm], by simp [validXfer]⟩
    let k : Fin 9 := ⟨r.val - L0, by omega⟩
    have hr_eq : r = ⟨L0 + k.val, by omega⟩ := by apply Fin.ext; dsimp [k]; omega
    rw [hr_eq, htail_step k]
    exact htail_val k

private lemma expandBlocksTail_three_step {m : ℕ} (bs : List (SlotPair m))
    (hvalid : BlockListValid (restBank m false) bs)
    (r s : Fin (6 * bs.length + 9 + 1)) (hrs : r.val + 3 ≤ s.val) :
    3 ≤ (Finset.univ.filter fun j : Fin (m + 3) =>
      computeGenVal (expandBlocksTail bs) r.val j ≠
        computeGenVal (expandBlocksTail bs) s.val j).card := by
  set steps := expandBlocksTail bs
  have hex_mod : ∀ rem : ℕ, rem < 3 →
      ∃ t : ℕ, r.val ≤ t ∧ t < s.val ∧ t < 6 * bs.length + 9 ∧ t % 3 = rem := by
    intro rem hrem
    have hsL : s.val ≤ 6 * bs.length + 9 := Nat.lt_succ_iff.mp s.isLt
    by_cases h0 : r.val % 3 = rem
    · exact ⟨r.val, le_rfl, by omega, by omega, h0⟩
    · by_cases h1 : (r.val + 1) % 3 = rem
      · exact ⟨r.val + 1, by omega, by omega, by omega, h1⟩
      · exact ⟨r.val + 2, by omega, by omega, by omega, by omega⟩
  obtain ⟨t0, ht0r, ht0s, ht0L, ht0m⟩ := hex_mod 0 (by omega)
  obtain ⟨t1, ht1r, ht1s, ht1L, ht1m⟩ := hex_mod 1 (by omega)
  obtain ⟨t2, ht2r, ht2s, ht2L, ht2m⟩ := hex_mod 2 (by omega)
  have hq0_ex : ∃ q0 : Fin (m + 3), q0.val ≤ m ∧ (steps ⟨t0, ht0L⟩).actsOn q0 = true := by
    by_cases hlt : t0 < 6 * bs.length
    · let b := t0 / 6
      have hb : b < bs.length := Nat.div_lt_of_lt_mul (by omega)
      have hsp := blockListValid_at hvalid b hb
      have h6 : t0 % 6 = 0 ∨ t0 % 6 = 3 := by omega
      rcases h6 with h0 | h3
      · have hs : steps ⟨t0, ht0L⟩ = (bs[b]).1 := by
          simp [steps, expandBlocksTail, hlt, expandBlocks, b, h0]
        rw [hs]; exact hsp.2.2.2.2.2.2.1
      · have hs : steps ⟨t0, ht0L⟩ = (bs[b]).2 := by
          simp [steps, expandBlocksTail, hlt, expandBlocks, b, h3]
        rw [hs]; exact hsp.2.2.2.2.2.2.2.1
    · refine ⟨anc0 m, by simp [anc0], ?_⟩
      have hd : t0 - 6 * bs.length = 0 ∨ t0 - 6 * bs.length = 3 ∨ t0 - 6 * bs.length = 6 := by omega
      simp only [steps, expandBlocksTail, dite_eq_right hlt]
      rcases hd with h | h | h <;> simp [h, tail9Gate, BankedGate.actsOn]
  obtain ⟨q0, hq0_le, hq0_act⟩ := hq0_ex
  have ha1_act : (steps ⟨t1, ht1L⟩).actsOn (anc1 m) = true := by
    by_cases hlt : t1 < 6 * bs.length
    · have h6 : t1 % 6 = 1 ∨ t1 % 6 = 4 := by omega
      rcases h6 with h1 | h4
      · simp [steps, expandBlocksTail, hlt, expandBlocks, h1, BankedGate.actsOn]
      · simp [steps, expandBlocksTail, hlt, expandBlocks, h4, BankedGate.actsOn]
    · have hd : t1 - 6 * bs.length = 1 ∨ t1 - 6 * bs.length = 4 ∨ t1 - 6 * bs.length = 7 := by omega
      simp only [steps, expandBlocksTail, dite_eq_right hlt]
      rcases hd with h | h | h <;> simp [h, tail9Gate, BankedGate.actsOn]
  have ha2_act : (steps ⟨t2, ht2L⟩).actsOn (anc2 m) = true := by
    by_cases hlt : t2 < 6 * bs.length
    · have h6 : t2 % 6 = 2 ∨ t2 % 6 = 5 := by omega
      rcases h6 with h2 | h5
      · simp [steps, expandBlocksTail, hlt, expandBlocks, h2, BankedGate.actsOn]
      · simp [steps, expandBlocksTail, hlt, expandBlocks, h5, BankedGate.actsOn]
    · have hd : t2 - 6 * bs.length = 2 ∨ t2 - 6 * bs.length = 5 ∨ t2 - 6 * bs.length = 8 := by omega
      simp only [steps, expandBlocksTail, dite_eq_right hlt]
      rcases hd with h | h | h <;> simp [h, tail9Gate, BankedGate.actsOn]
  have hq0_ne : computeGenVal steps r.val q0 ≠ computeGenVal steps s.val q0 :=
    ne_of_lt (computeGenVal_lt_of_actsOn steps ht0r ht0s ht0L hq0_act)
  have ha1_ne : computeGenVal steps r.val (anc1 m) ≠ computeGenVal steps s.val (anc1 m) :=
    ne_of_lt (computeGenVal_lt_of_actsOn steps ht1r ht1s ht1L ha1_act)
  have ha2_ne : computeGenVal steps r.val (anc2 m) ≠ computeGenVal steps s.val (anc2 m) :=
    ne_of_lt (computeGenVal_lt_of_actsOn steps ht2r ht2s ht2L ha2_act)
  have hne01 : q0 ≠ anc1 m := by intro h; rw [h] at hq0_le; simp [anc1] at hq0_le
  have hne02 : q0 ≠ anc2 m := by intro h; rw [h] at hq0_le; simp [anc2] at hq0_le
  have hne12 : anc1 m ≠ anc2 m := anc1_ne_anc2 m
  let T : Finset (Fin (m + 3)) := {q0, anc1 m, anc2 m}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne12]
    · simp [hne01, hne02]
  have hsub : T ⊆ Finset.univ.filter fun j : Fin (m + 3) =>
      computeGenVal steps r.val j ≠ computeGenVal steps s.val j := by
    intro j hj
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl | rfl <;> assumption
  calc 3 = T.card := hTcard.symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Construct a `ValidBankedCircuit (m + 3) (6 * bs.length + 9)` from any valid block list `bs`
    returning to Bank `A`. -/
noncomputable def mkCircuitWithTail {m : ℕ} (bs : List (SlotPair m))
    (hvalid : BlockListValid (restBank m false) bs)
    (hfin : blockListFinalBank (restBank m false) bs = restBank m false) :
    ValidBankedCircuit (m + 3) (6 * bs.length + 9) :=
  mkValidBankedCircuit (restBank m false) (expandBlocksTail bs)
    (expandBlocksTail_bank_valid_fin bs hvalid hfin).1
    (expandBlocksTail_three_step bs hvalid)

private lemma mkCircuitWithTail_diag_zero {m : ℕ} (bs : List (SlotPair m))
    (hvalid : BlockListValid (restBank m false) bs)
    (hfin : blockListFinalBank (restBank m false) bs = restBank m false) :
    circuitPrefixU (mkCircuitWithTail bs hvalid hfin) (Fin.last (6 * bs.length + 9))
        (fun _ => false) (fun _ => false) =
      blockListMat bs (fun _ => false) (fun _ => false) := by
  set C := mkCircuitWithTail bs hvalid hfin
  set C0 := mkCircuitFromBlocks (restBank m false) bs hvalid
  have hpre : ∀ r : ℕ, (hr : r ≤ 6 * bs.length) →
      circuitPrefixU C ⟨r, by omega⟩ = circuitPrefixU C0 ⟨r, by omega⟩ := by
    intro r hr
    induction r with
    | zero => simp [circuitPrefixU_zero]
    | succ r ih =>
      have hr' : r < 6 * bs.length := by omega
      have h1 : circuitPrefixU C ⟨r + 1, by omega⟩ =
          stepGateMat C ⟨r, by omega⟩ * circuitPrefixU C ⟨r, by omega⟩ :=
        (circuitPrefixU_step C ⟨r, by omega⟩).symm
      have h2 : circuitPrefixU C0 ⟨r + 1, by omega⟩ =
          stepGateMat C0 ⟨r, hr'⟩ * circuitPrefixU C0 ⟨r, by omega⟩ :=
        (circuitPrefixU_step C0 ⟨r, hr'⟩).symm
      have hstep_eq : stepGateMat C ⟨r, by omega⟩ = stepGateMat C0 ⟨r, hr'⟩ := by
        simp [stepGateMat, C, C0, mkCircuitWithTail, mkCircuitFromBlocks, mkValidBankedCircuit,
          expandBlocksTail, hr']
      rw [h1, h2, hstep_eq, ih (by omega)]
  have hL0_eq : circuitPrefixU C ⟨6 * bs.length, by omega⟩ = blockListMat bs := by
    rw [hpre (6 * bs.length) le_rfl]
    exact mkCircuitFromBlocks_unitary (restBank m false) bs hvalid
  have htail_pres : ∀ (k : ℕ) (hk : k < 9) (M : Matrix (Fin (m + 3) → Bool) (Fin (m + 3) → Bool) ℂ),
      (stepGateMat C ⟨6 * bs.length + k, by omega⟩ * M) (fun _ => false) (fun _ => false) =
        M (fun _ => false) (fun _ => false) := by
    intro k hk M
    have hs : C.steps ⟨6 * bs.length + k, by omega⟩ = tail9Gate m ⟨k, hk⟩ := by
      simp [C, mkCircuitWithTail, mkValidBankedCircuit, expandBlocksTail]
    unfold stepGateMat
    rw [hs]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [tail9Gate, bankedGateMat, Matrix.diagonal_mul]
  have hstep_k : ∀ k : ℕ, (hk : k ≤ 9) →
      circuitPrefixU C ⟨6 * bs.length + k, by omega⟩ (fun _ => false) (fun _ => false) =
        blockListMat bs (fun _ => false) (fun _ => false) := by
    intro k hk
    induction k with
    | zero => simpa using congrFun (congrFun hL0_eq (fun _ => false)) (fun _ => false)
    | succ k ih =>
      have hk' : k < 9 := by omega
      have h1 : circuitPrefixU C ⟨6 * bs.length + k + 1, by omega⟩ =
          stepGateMat C ⟨6 * bs.length + k, by omega⟩ * circuitPrefixU C ⟨6 * bs.length + k, by omega⟩ :=
        (circuitPrefixU_step C ⟨6 * bs.length + k, by omega⟩).symm
      have hidx : (⟨6 * bs.length + (k + 1), by omega⟩ : Fin (6 * bs.length + 9 + 1)) =
          ⟨6 * bs.length + k + 1, by omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hidx, h1, htail_pres k hk', ih (by omega)]
  exact hstep_k 9 le_rfl

private lemma mkCircuitWithTail_balanced {m : ℕ} (bs : List (SlotPair m))
    (hvalid : BlockListValid (restBank m false) bs)
    (hfin : blockListFinalBank (restBank m false) bs = restBank m false)
    (hbal : BlockListBal 0 bs) :
    ∀ k : ℕ, 2 * k ≤ 6 * bs.length + 9 →
      |czImbalance (mkCircuitWithTail bs hvalid hfin) k| ≤ 1 := by
  set C := mkCircuitWithTail bs hvalid hfin
  set C0 := mkCircuitFromBlocks (restBank m false) bs hvalid
  have htail_not_cz : ∀ k : Fin 9, isCZStep (tail9Gate m k) = 0 := by
    intro k; fin_cases k <;> simp [tail9Gate, isCZStep]
  have hpre : ∀ k : ℕ, 2 * k ≤ 6 * bs.length → czImbalance C k = czImbalance C0 k := by
    intro k hk
    unfold czImbalance
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : 2 * j.val + 1 < 6 * bs.length := by omega
    have hj0 : 2 * j.val < 6 * bs.length := by omega
    simp only [hj1, show 2 * j.val + 1 < 6 * bs.length + 9 by omega, ↓reduceDIte]
    simp [C, C0, mkCircuitWithTail, mkCircuitFromBlocks, mkValidBankedCircuit,
      expandBlocksTail, hj0, hj1]
  intro k hk
  by_cases hk0 : 2 * k ≤ 6 * bs.length
  · rw [hpre k hk0]
    exact mkCircuitFromBlocks_balanced (restBank m false) bs hvalid hbal k hk0
  · have hge : 3 * bs.length ≤ k := by omega
    have hconst : czImbalance C k = czImbalance C (3 * bs.length) := by
      have hstep : ∀ d : ℕ, 2 * (3 * bs.length + d) ≤ 6 * bs.length + 9 →
          czImbalance C (3 * bs.length + d) = czImbalance C (3 * bs.length) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          have hlt : 2 * (3 * bs.length + d) + 1 < 6 * bs.length + 9 := by omega
          have hsucc : czImbalance C ((3 * bs.length + d) + 1) =
              czImbalance C (3 * bs.length + d) +
                (isCZStep (C.steps ⟨2 * (3 * bs.length + d), by omega⟩) -
                 isCZStep (C.steps ⟨2 * (3 * bs.length + d) + 1, hlt⟩)) := by
            unfold czImbalance
            rw [Fin.sum_univ_castSucc]
            simp [Fin.last, hlt]
          have hn1 : ¬ 2 * (3 * bs.length + d) < 6 * bs.length := by omega
          have hn2 : ¬ 2 * (3 * bs.length + d) + 1 < 6 * bs.length := by omega
          have hc1 : isCZStep (C.steps ⟨2 * (3 * bs.length + d), by omega⟩) = 0 := by
            simp only [C, mkCircuitWithTail, mkValidBankedCircuit, expandBlocksTail, dite_eq_right hn1]
            exact htail_not_cz _
          have hc2 : isCZStep (C.steps ⟨2 * (3 * bs.length + d) + 1, hlt⟩) = 0 := by
            simp only [C, mkCircuitWithTail, mkValidBankedCircuit, expandBlocksTail, dite_eq_right hn2]
            exact htail_not_cz _
          rw [show 3 * bs.length + (d + 1) = (3 * bs.length + d) + 1 by omega,
              hsucc, hc1, hc2, sub_self, add_zero]
          exact ih (by omega)
      have hkeq : k = 3 * bs.length + (k - 3 * bs.length) := by omega
      rw [hkeq]
      exact hstep (k - 3 * bs.length) (by omega)
    rw [hconst, hpre (3 * bs.length) (by omega)]
    exact mkCircuitFromBlocks_balanced (restBank m false) bs hvalid hbal (3 * bs.length) (by omega)

/-- Compiled odd step count for `W : List (UnivGate (padLogicalN n))`. -/
def compiled14Length {n : ℕ} (W : List (UnivGate (padLogicalN n))) : ℕ :=
  6 * (compileBlocksReturnA W).length + 9

/-- Constructive compiler from ANY circuit `W : List (UnivGate (padLogicalN n))` into a
    `ValidFourteenModeCircuit (compiled14Qubits n) (compiled14Length W)`. -/
noncomputable def compileCircuit14 {n : ℕ} (W : List (UnivGate (padLogicalN n))) :
    ValidFourteenModeCircuit (compiled14Qubits n) (compiled14Length W) :=
  let m := padLogicalN n
  let bs := compileBlocksReturnA W
  let hspec := compileBlocksReturnA_spec W
  { circ := mkCircuitWithTail bs hspec.2.1 hspec.2.2.1
    hn_pos := compiled14Qubits_pos n
    hn_even := compiled14Qubits_even n
    hL_odd := by unfold compiled14Length; omega
    hinit_A := fun j => by simp [mkCircuitWithTail, mkValidBankedCircuit, restBank]
    hfin_A := fun j => by
      change computeBank (restBank m false) (expandBlocksTail bs) (6 * bs.length + 9) j = QBank.A
      rw [(expandBlocksTail_bank_valid_fin bs hspec.2.1 hspec.2.2.1).2]
    hinit_circ_sep := fun t ht => by
      refine ⟨anc1 m, by simp [anc1, compiled14Qubits, m], ?_⟩
      change computeGenVal (expandBlocksTail bs) t.val (anc1 m) ≠ 0
      have h1L : 1 < 6 * bs.length + 9 := by omega
      have hact1 : (expandBlocksTail bs ⟨1, h1L⟩).actsOn (anc1 m) = true := by
        by_cases hlt : 1 < 6 * bs.length
        · simp [expandBlocksTail, hlt, expandBlocks, BankedGate.actsOn, m]
        · have hbs0 : bs.length = 0 := by omega
          simp [expandBlocksTail, hbs0, tail9Gate, BankedGate.actsOn, m]
      have hlt_gen := computeGenVal_lt_of_actsOn (expandBlocksTail bs)
        (r := 0) (t := 1) (s := t.val) (by omega) (by omega) h1L hact1
      simp only [computeGenVal] at hlt_gen
      omega
    hcirc_uninit_sep := fun t ht => by
      refine ⟨anc2 m, by simp [anc2], ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      change computeGenVal (expandBlocksTail bs) t.val (anc2 m) =
        computeGenVal (expandBlocksTail bs) (6 * bs.length + 9) (anc2 m) at hv
      have hlastL : 6 * bs.length + 8 < 6 * bs.length + 9 := by omega
      have hact_last : (expandBlocksTail bs ⟨6 * bs.length + 8, hlastL⟩).actsOn (anc2 m) = true := by
        simp [expandBlocksTail, tail9Gate, BankedGate.actsOn, m]
      have ht_le : t.val ≤ 6 * bs.length + 8 := by
        unfold compiled14Length at ht; dsimp only [bs]; omega
      have hlt_gen := computeGenVal_lt_of_actsOn (expandBlocksTail bs)
        (r := t.val) (t := 6 * bs.length + 8) (s := 6 * bs.length + 9)
        ht_le (by omega) hlastL hact_last
      omega }

/-- Embedded uncompute circuit `(uncomputeCircuit V out)` lifted to `padLogicalN n` logical qubits. -/
def embeddedUncompute {n : ℕ} (V : List (UnivGate n)) (out : Fin n) :
    List (UnivGate (padLogicalN n)) :=
  (uncomputeCircuit V out).map (embedGate (padLogicalN_ge n))

/-- Compiled odd step count of the uncompute circuit for `(V, out)`. -/
def compiled14UncomputeLength {n : ℕ} (V : List (UnivGate n)) (out : Fin n) : ℕ :=
  compiled14Length (embeddedUncompute V out)

/-- **Constructive Compiler from ANY Universal Circuit `(V, out)` into a Balanced
    `ValidFourteenModeCircuit`** ready for 14-mode single-particle Green's function readout. -/
noncomputable def compileUncompute14 {n : ℕ} (V : List (UnivGate n)) (out : Fin n) :
    ValidFourteenModeCircuit (compiled14Qubits n) (compiled14UncomputeLength V out) :=
  compileCircuit14 (embeddedUncompute V out)

theorem compiled14UncomputeLength_le {n : ℕ} (V : List (UnivGate n)) (out : Fin n) :
    compiled14UncomputeLength V out ≤ 36 * V.length + 120 := by
  have h1 := (compileBlocksReturnA_spec (embeddedUncompute V out)).1
  have h2 : (embeddedUncompute V out).length = 2 * V.length + 4 := by
    simp [embeddedUncompute, uncomputeCircuit_length]
  unfold compiled14UncomputeLength compiled14Length
  omega

theorem compileUncompute14_balanced {n : ℕ} (V : List (UnivGate n)) (out : Fin n) :
    ∀ k : ℕ, 2 * k ≤ compiled14UncomputeLength V out →
      |czImbalance (compileUncompute14 V out).circ k| ≤ 1 := by
  have hspec := compileBlocksReturnA_spec (embeddedUncompute V out)
  exact mkCircuitWithTail_balanced (compileBlocksReturnA (embeddedUncompute V out))
    hspec.2.1 hspec.2.2.1 hspec.2.2.2.1

theorem compileUncompute14_diag {n : ℕ} (V : List (UnivGate n)) (out : Fin n) :
    circuitPrefixU (compileUncompute14 V out).circ (Fin.last (compiled14UncomputeLength V out))
        (fun _ => false) (fun _ => false) =
      ((1 - 2 * acceptProb V out (fun _ => false) : ℝ) : ℂ) := by
  have hspec := compileBlocksReturnA_spec (embeddedUncompute V out)
  have h1 := mkCircuitWithTail_diag_zero (compileBlocksReturnA (embeddedUncompute V out))
    hspec.2.1 hspec.2.2.1
  have hpad : padAnc (n := padLogicalN n) (fun _ => false) = fun _ => false := by
    funext q; simp [padAnc]
  calc circuitPrefixU (compileUncompute14 V out).circ (Fin.last (compiled14UncomputeLength V out))
          (fun _ => false) (fun _ => false)
      = blockListMat (compileBlocksReturnA (embeddedUncompute V out))
          (fun _ => false) (fun _ => false) := h1
    _ = univCircuitMat ((embeddedUncompute V out).map liftUnivGate)
          (fun _ => false) (fun _ => false) := hspec.2.2.2.2
    _ = univCircuitMat ((embeddedUncompute V out).map liftUnivGate)
          (padAnc (fun _ => false)) (padAnc (fun _ => false)) := by rw [hpad]
    _ = univCircuitMat (embeddedUncompute V out) (fun _ => false) (fun _ => false) :=
        univCircuitMat_map_lift_padAnc (embeddedUncompute V out) (fun _ => false) (fun _ => false)
    _ = univCircuitMat (uncomputeCircuit V out) (fun _ => false) (fun _ => false) :=
        univCircuitMat_map_embed_zero (padLogicalN_ge n) (uncomputeCircuit V out)
    _ = ((1 - 2 * acceptProb V out (fun _ => false) : ℝ) : ℂ) :=
        univCircuitMat_uncompute_diag V out (fun _ => false)

end CompilerIntoValidFourteenModeCircuit


/-! ## Part 3: Unified End-to-End Theorem 8 + Explicit Gap-Ratio Corollary & Concrete Witness -/

section UnifiedEndToEndTheoremEight

set_option maxHeartbeats 600000 in
/-- **Unified End-to-End Theorem 8 (14-Mode Bare Impurity, Filled Fermi Sea, Single-Particle
    Greater Green's Function Readout, and Strict Bath-Gap / Polynomial Gap-Ratio Corollary)**:

    Starting from ONLY an arbitrary universal quantum circuit `V : List (UnivGate n)` over
    `{H, T, T†, CZ}`, an output qubit `out : Fin n`, and a detuning scale `Δ_det > 0` — with
    ZERO circuit-validity, balance, amplitude, or unitary hypotheses — constructively builds:
    - `n_tot ≤ n + 6` (even), `L_circ ≤ 36 * V.length + 120` (odd), and a balanced
      `ValidFourteenModeCircuit n_tot L_circ`,
    - signed integer dressed energies `k : Fin N → ℤ` with `ε p = (k p : ℝ) * Δ_det` obeying the
      **strict bath gap** `∀ p, Δ_det ≤ |ε p|` and **polynomial gap ratio**
      `∀ p, |ε p| / Δ_det ≤ (4 * n_tot + 4) * (N^4 + N^6 + 2)` (so `E / Δ_det = poly(n, |V|)`),
      with unique filled `n_tot`-particle reservoir Fermi-sea ground state and many-body gap `≥ Δ_det`,
    - an exact 14-channel disjoint star-graph single-particle Hamiltonian `h_quad` (zero bath–bath
      and zero inter-impurity couplings) with strictly unhybridized readout modes `d_in = impIdx 12`
      and `d_out = impIdx 13`,
    - the exact Bogoliubov Fock-space unitary `U` mapping `H₀_diag ↦ quadOp h_quad` and
      `fixedImpurity14 ↦ fixedImpurity14Bare`, with `fixedImpurity14Bare` annihilating the
      bare-basis Fermi sea `U *ᵥ |FS⟩`,
    - explicit polynomial bounds on `1 / effKrawtchoukScale14`, `β`, `1 / g`, and `T`,
    such that the **actual bare single-particle greater Green's function**
      `G_gt_bare = Tr(ρ_β(H_bare) e^{i H_bare T} d_out e^{-i H_bare T} d_in†)`
    of the true bare Hamiltonian `H_bare = quadOp h_quad + (g : ℂ) • fixedImpurity14Bare u_in u_out impIdx`
    achieves `|r - (1 - 2 * acceptProb V out 0^n)| ≤ 1 / 10` and the unconditional `±7/30`
    BQP YES/NO decision separation. -/
theorem theorem_eight_complete_end_to_end
    {n : ℕ} (V : List (UnivGate n)) (out : Fin n)
    {Δ_det : ℝ} (hΔ : 0 < Δ_det) :
    let n_tot := compiled14Qubits n
    let L_circ := compiled14UncomputeLength V out
    let V14 := compileUncompute14 V out
    let N := modes14 n_tot L_circ
    let M := totalSteps14 n_tot L_circ
    let u_in := uIn14 V14.circ
    let u_out := uOut14 V14.circ
    0 < n_tot ∧ n_tot % 2 = 0 ∧ n_tot ≤ n + 6 ∧
    L_circ % 2 = 1 ∧ L_circ ≤ 36 * V.length + 120 ∧
    0 < u_in ∧ u_in ≤ 1 ∧ 0 < u_out ∧ u_out ≤ 1 ∧
    (∀ k : ℕ, 2 * k ≤ L_circ → |czImbalance V14.circ k| ≤ 1) ∧
    1 / effKrawtchoukScale14 V14.circ ≤
      4 * ((n_tot + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 4 *
        ((8 * n_tot * (L_circ + 1) + 8 * n_tot + 4 : ℕ) : ℝ) ^ 6 ∧
    ∃ (k : Fin N → ℤ)
      (impIdx : Fin 14 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (β g T : ℝ),
      (∀ j : Fin n_tot, k (resMode14 j) ≤ -1) ∧
      (∀ p : Fin N, (∀ j : Fin n_tot, p ≠ resMode14 j) → 1 ≤ k p) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      (∀ p : Fin N, Δ_det ≤ |ε p|) ∧
      (∀ p : Fin N, |ε p| ≤ (((4 * n_tot + 4 : ℕ) : ℝ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℝ)) * Δ_det) ∧
      (∀ p : Fin N, |ε p| / Δ_det ≤ ((4 * n_tot + 4 : ℕ) : ℝ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℝ)) ∧
      fermiSeaConfig ε = fermiSea14 n_tot L_circ ∧
      (∀ c : Fin N → Bool, c ≠ fermiSea14 n_tot L_circ →
        fermiSeaEnergy ε (fermiSea14 n_tot L_circ) + Δ_det ≤ fermiSeaEnergy ε c) ∧
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = eta14C V14.circ α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 14, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      impIdx 12 = mainClkMode14 0 ∧
      (∀ j : Fin N, j ≠ impIdx 12 → h_quad (impIdx 12) j = 0) ∧
      impIdx 13 = mainClkMode14 (Fin.last M) ∧
      (∀ j : Fin N, j ≠ impIdx 13 → h_quad (impIdx 13) j = 0) ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ i : Fin N, U * dressedAnnihilate (fun p => W_sp i p) * Uᴴ = jwAnnihilate i) ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      U * H₀_diag * Uᴴ = quadOp h_quad ∧
      U * fixedImpurity14 u_in u_out (eta14C V14.circ) * Uᴴ = fixedImpurity14Bare u_in u_out impIdx ∧
      fixedImpurity14Bare u_in u_out impIdx *ᵥ
        (U *ᵥ (fockBasisVec (fermiSea14 n_tot L_circ)).ofLp) = 0 ∧
      0 < β ∧ β ≤ ((N : ℝ) + 7) / Δ_det ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = 20 * (2 * B_0 * β + 2 * B_0 / Δ_det +
        (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScale14 V14.circ)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScale14 V14.circ) ∧
      let H_bare := quadOp h_quad + (g : ℂ) • fixedImpurity14Bare u_in u_out impIdx
      let G_gt_bare :=
        (gibbs H_bare β *
          ((fockEvol H_bare T)ᴴ * jwAnnihilate (impIdx 13) *
            fockEvol H_bare T * (jwAnnihilate (impIdx 12))ᴴ)).trace
      let r := (I ^ M * Complex.exp (I * ((ε (impIdx 12) : ℂ) * (T : ℂ))) * G_gt_bare).re
      |r - (1 - 2 * acceptProb V out (fun _ => false))| ≤ 1 / 10 ∧
      (2 / 3 ≤ acceptProb V out (fun _ => false) → r ≤ -(7 / 30)) ∧
      (acceptProb V out (fun _ => false) ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro n_tot L_circ V14 N M u_in u_out
  have hbal := compileUncompute14_balanced V out
  have hamp := compileUncompute14_diag V out
  have hpoly := effKrawtchoukScale14_inv_poly_of_balanced V14 hbal
  have huin := uIn14_bounds V14.circ
  have huout := uOut14_bounds V14.circ
  obtain ⟨k, impIdx, W_sp, h_quad, U, β, g, T,
    hk_neg, hk_pos, hε_gap, hε_ub, hε_ratio, hfs_eq, hgap,
    himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero,
    himp12, hquad12, himp13, hquad13,
    hU1, hU2, hU_dressed, hH0_link, hImp_link, hBare_ann,
    hβ_pos, hβ_le, _, hg_pos, hinv_g, hT_pos, hT_eq, herr, hyes, hno⟩ :=
    theorem_eight_14mode_bare_linked_bqp_readout V14 (acceptProb V out (fun _ => false))
      hamp hbal hΔ
  exact ⟨compiled14Qubits_pos n, compiled14Qubits_even n, compiled14Qubits_le n,
    V14.hL_odd, compiled14UncomputeLength_le V out,
    huin.1, le_trans huin.2 (by norm_num), huout.1, le_trans huout.2 (by norm_num), hbal, hpoly,
    k, impIdx, W_sp, h_quad, U, β, g, T,
    hk_neg, hk_pos, hε_gap, hε_ub, hε_ratio, hfs_eq, hgap,
    himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero,
    himp12, hquad12, himp13, hquad13,
    hU1, hU2, hU_dressed, hH0_link, hImp_link, hBare_ann,
    hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, hT_eq, herr, hyes, hno⟩

/-- **Zero-Hypothesis Concrete YES Witness for Complete End-to-End Theorem 8**:
    Instantiates `theorem_eight_complete_end_to_end` on `witnessCircuit` (a 2-qubit universal
    circuit exercising all four gates `H, T, T†, CZ` with `acceptProb = 1`) at `Δ_det = 1`,
    producing `n_tot = 6`, odd `L_circ ≤ 444`, strict bath gap `1 ≤ |ε p|` with polynomial
    bandwidth/gap ratio, exact 14-channel star-graph + bare 14-mode impurity Hamiltonian
    annihilating the bare Fermi sea, and explicit YES readout `r ≤ -(7 / 30)` on the bare
    single-particle greater Green's function `G^>_{out,in}(T)`. -/
theorem theorem_eight_complete_yes_witness :
    let n_tot := compiled14Qubits 2
    let L_circ := compiled14UncomputeLength witnessCircuit 0
    let V14 := compileUncompute14 witnessCircuit 0
    let N := modes14 n_tot L_circ
    let M := totalSteps14 n_tot L_circ
    let u_in := uIn14 V14.circ
    let u_out := uOut14 V14.circ
    n_tot = 6 ∧ L_circ % 2 = 1 ∧ L_circ ≤ 444 ∧
    ∃ (k : Fin N → ℤ)
      (impIdx : Fin 14 → Fin N) (_W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (β g T : ℝ),
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * 1
      (∀ p : Fin N, (1 : ℝ) ≤ |ε p|) ∧
      (∀ p : Fin N, |ε p| ≤ (((4 * n_tot + 4 : ℕ) : ℝ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℝ)) * 1) ∧
      fermiSeaConfig ε = fermiSea14 n_tot L_circ ∧
      impIdx 12 = mainClkMode14 0 ∧
      (∀ j : Fin N, j ≠ impIdx 12 → h_quad (impIdx 12) j = 0) ∧
      impIdx 13 = mainClkMode14 (Fin.last M) ∧
      (∀ j : Fin N, j ≠ impIdx 13 → h_quad (impIdx 13) j = 0) ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
      U * H₀_diag * Uᴴ = quadOp h_quad ∧
      U * fixedImpurity14 u_in u_out (eta14C V14.circ) * Uᴴ = fixedImpurity14Bare u_in u_out impIdx ∧
      fixedImpurity14Bare u_in u_out impIdx *ᵥ
        (U *ᵥ (fockBasisVec (fermiSea14 n_tot L_circ)).ofLp) = 0 ∧
      0 < β ∧ 0 < g ∧ 0 < T ∧
      let H_bare := quadOp h_quad + (g : ℂ) • fixedImpurity14Bare u_in u_out impIdx
      let G_gt_bare :=
        (gibbs H_bare β *
          ((fockEvol H_bare T)ᴴ * jwAnnihilate (impIdx 13) *
            fockEvol H_bare T * (jwAnnihilate (impIdx 12))ᴴ)).trace
      let r := (I ^ M * Complex.exp (I * ((ε (impIdx 12) : ℂ) * (T : ℂ))) * G_gt_bare).re
      r ≤ -(7 / 30) := by
  have h := theorem_eight_complete_end_to_end witnessCircuit 0 (Δ_det := 1) (by norm_num)
  rcases h with ⟨_, _, _, hLodd, hLle, _, _, _, _, _, _,
    k, impIdx, W_sp, h_quad, U, β, g, T,
    _, _, hε_gap, hε_ub, _, hfs_eq, _,
    _, _, _, _, _, _, _, _,
    himp12, hquad12, himp13, hquad13,
    hU1, hU2, _, hH0_link, hImp_link, hBare_ann,
    hβ_pos, _, hg_pos, _, hT_pos, _, _, hyes, _⟩
  refine ⟨by decide, hLodd, by simpa [witnessCircuit] using hLle,
    k, impIdx, W_sp, h_quad, U, β, g, T,
    hε_gap, hε_ub, hfs_eq, himp12, hquad12, himp13, hquad13,
    hU1, hU2, hH0_link, hImp_link, hBare_ann,
    hβ_pos, hg_pos, hT_pos, ?_⟩
  exact hyes (by rw [witnessCircuit_acceptProb]; norm_num)

end UnifiedEndToEndTheoremEight

end ImpurityComplexity
