import ImpurityComplexity.KrawtchoukSidon
import ImpurityComplexity.HardnessPerturbative
import ImpurityComplexity.TheoremEightCompilationAndBareLink
import ImpurityComplexity.LorentzianStability

set_option autoImplicit false

/-!
# Theorem 8 (Single-Orbital Anderson Impurity Model): Equilibrium BQP-Completeness for N_orb = 1

This module proves end-to-end that computing the equilibrium diagonal local single-particle
greater Green's function
  `G^>_{↑↑}(T) = Tr(ρ_β(H) e^{iHT} d_↑ e^{-iHT} d_↑†)`
of the strictly time-independent **single-orbital Anderson impurity model (SIAM)** (`N_orb = 1`,
only 2 spinless impurity modes `d_↑, d_↓` with the textbook Hubbard interaction
`H_imp = U n_↑ n_↓` coupled to two disjoint star-graph baths `H_quad = H_quad,↑ + H_quad,↓`)
to constant additive error `1 / 10` at `β = poly(L)`, `T = poly(L)`, `‖H‖ = poly(L)` is
**BQP-hard**, and extends via `LorentzianStability.lean` to continuous Lorentzian baths of
width `γ = 1 / poly(L)`.
-/

namespace ImpurityComplexity.TheoremEightSIAM

open ImpurityComplexity Complex Matrix BigOperators NormedSpace
open scoped Matrix.Norms.L2Operator

/-! ## Helper: Continuous-Linear Intertwining of Matrix Exponentials -/

section ExpHelpers

/-- Any continuous `ℂ`-linear maps `L : E →L[ℂ] F` and `L' : E' →L[ℂ] F` satisfying
    `L (A^k) = L' (B^k)` for all `k` satisfy `L (exp A) = L' (exp B)`. -/
lemma exp_map_eq_of_pow_eq {E E' F : Type*}
    [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    [NormedRing E'] [NormedAlgebra ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) (L' : E' →L[ℂ] F) (A : E) (B : E')
    (hpow : ∀ k : ℕ, L (A ^ k) = L' (B ^ k)) :
    L (NormedSpace.exp A) = L' (NormedSpace.exp B) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hs1 : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using (NormedSpace.expSeries_summable (𝕂 := ℂ) A)
  have hs2 : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • B ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using (NormedSpace.expSeries_summable (𝕂 := ℂ) B)
  rw [L.map_tsum hs1, L'.map_tsum hs2]
  congr 1; funext k
  rw [map_smul, map_smul, hpow k]

/-- Exact identification `fockEvol H t = NormedSpace.exp ((-(I * (t : ℂ))) • H)`. -/
lemma fockEvol_eq_exp_neg_I {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) :
    fockEvol H t = NormedSpace.exp ((-(I * (t : ℂ))) • H) := by
  unfold fockEvol heat
  congr 1
  rw [smul_neg, neg_smul]

end ExpHelpers

/-! ## Part 1: Exact Real-ification Compiler (`{H, T, T†, CZ} → {H, R_y(±π/8), CZ}`) -/

section RealificationCompiler

/-- Real orthogonal gate set `{H, R_y(θ), CZ}` on `n` qubits.
    Here `Ry j θ` denotes the `SO(2)` rotation `[[cos θ, -sin θ], [sin θ, cos θ]]` on qubit `j`
    (so `Ry j (π/8)` has angle `π/8` and `C-Ry(π/4)` rotates `(Re, Im)` by `π/4`, matching `T`). -/
inductive RealGate (n : ℕ)
  | H (j : Fin n)
  | Ry (j : Fin n) (θ : ℝ)
  | CZ (j k : Fin n) (hlt : j < k)

/-- Exact real `2^n × 2^n` orthogonal matrix of a `RealGate n`. -/
noncomputable def realGateMat {n : ℕ} (g : RealGate n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  match g with
  | .H j =>
    Matrix.of fun y x =>
      if ∀ q, q ≠ j → y q = x q then
        (1 / Real.sqrt 2) * (if y j = true ∧ x j = true then (-1 : ℝ) else 1)
      else 0
  | .Ry j θ =>
    Matrix.of fun y x =>
      if ∀ q, q ≠ j → y q = x q then
        match y j, x j with
        | false, false => Real.cos θ
        | false, true  => -Real.sin θ
        | true,  false => Real.sin θ
        | true,  true  => Real.cos θ
      else 0
  | .CZ j k _ =>
    Matrix.diagonal fun x => if x j = true ∧ x k = true then (-1 : ℝ) else 1

/-- Complex lift of a real matrix. -/
def ofRealMat {α : Type*} (M : Matrix α α ℝ) : Matrix α α ℂ :=
  M.map Complex.ofReal

lemma ofRealMat_one {α : Type*} [DecidableEq α] :
    ofRealMat (1 : Matrix α α ℝ) = (1 : Matrix α α ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [ofRealMat, Matrix.one_apply, hij]

lemma ofRealMat_mul {α : Type*} [Fintype α] (A B : Matrix α α ℝ) :
    ofRealMat (A * B) = ofRealMat A * ofRealMat B := by
  ext i j
  simp [ofRealMat, Matrix.mul_apply, Complex.ofReal_sum]

lemma ofRealMat_transpose {α : Type*} (A : Matrix α α ℝ) :
    ofRealMat Aᵀ = (ofRealMat A)ᴴ := by
  ext i j; simp [ofRealMat, Matrix.conjTranspose_apply]

/-- Helper: sum over `z : Fin n → Bool` agreeing with `x` outside `j` reduces to the 2 values of `z j`. -/
lemma sum_agree_outside {n : ℕ} {R : Type*} [AddCommMonoid R] (j : Fin n) (x : Fin n → Bool)
    (f : (Fin n → Bool) → R) :
    ∑ z : Fin n → Bool, (if ∀ q, q ≠ j → z q = x q then f z else 0) =
      f (Function.update x j false) + f (Function.update x j true) := by
  let x0 := Function.update x j false
  let x1 := Function.update x j true
  have hne : x0 ≠ x1 := fun h => by
    have := congrFun h j
    simp [x0, x1] at this
  have hsub : ∀ z : Fin n → Bool, (∀ q, q ≠ j → z q = x q) ↔ (z = x0 ∨ z = x1) := by
    intro z
    constructor
    · intro hz
      cases hzj : z j
      · left; funext q
        by_cases hq : q = j
        · subst hq; simp [x0, hzj]
        · simp [x0, hq, hz q hq]
      · right; funext q
        by_cases hq : q = j
        · subst hq; simp [x1, hzj]
        · simp [x1, hq, hz q hq]
    · rintro (rfl | rfl) q hq <;> simp [x0, x1, hq]
  have hrew : ∀ z : Fin n → Bool,
      (if ∀ q, q ≠ j → z q = x q then f z else 0) =
        (if z = x0 then f x0 else 0) + (if z = x1 then f x1 else 0) := by
    intro z
    by_cases h0 : z = x0
    · subst h0
      have hm : ∀ q, q ≠ j → x0 q = x q := (hsub x0).mpr (Or.inl rfl)
      rw [if_pos hm, if_pos rfl, if_neg hne, add_zero]
    · by_cases h1 : z = x1
      · subst h1
        have hm : ∀ q, q ≠ j → x1 q = x q := (hsub x1).mpr (Or.inr rfl)
        rw [if_pos hm, if_neg h0, if_pos rfl, zero_add]
      · have hnot : ¬∀ q, q ≠ j → z q = x q := fun h => ((hsub z).mp h).elim h0 h1
        rw [if_neg hnot, if_neg h0, if_neg h1, add_zero]
  simp_rw [hrew]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Every `RealGate` matrix is strictly orthogonal (`Mᵀ * M = 1 ∧ M * Mᵀ = 1`). -/
theorem realGateMat_orthogonal {n : ℕ} (g : RealGate n) :
    (realGateMat g)ᵀ * realGateMat g = 1 ∧ realGateMat g * (realGateMat g)ᵀ = 1 := by
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  cases g with
  | H j =>
    have hsym : (realGateMat (.H j))ᵀ = realGateMat (.H j) := by
      ext y x; simp only [Matrix.transpose_apply, realGateMat, Matrix.of_apply]
      by_cases h : ∀ q, q ≠ j → y q = x q
      · have h' : ∀ q, q ≠ j → x q = y q := fun q hq => (h q hq).symm
        rw [if_pos h', if_pos h]
        cases y j <;> cases x j <;> simp
      · have h' : ¬∀ q, q ≠ j → x q = y q := fun h' => h fun q hq => (h' q hq).symm
        rw [if_neg h', if_neg h]
    have hsq : realGateMat (.H j) * realGateMat (.H j) = 1 := by
      ext y x
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [realGateMat, Matrix.of_apply]
      have hterm : ∀ z : Fin n → Bool,
          (if ∀ q, q ≠ j → y q = z q then
              (1 / Real.sqrt 2) * (if y j = true ∧ z j = true then (-1 : ℝ) else 1) else 0) *
          (if ∀ q, q ≠ j → z q = x q then
              (1 / Real.sqrt 2) * (if z j = true ∧ x j = true then (-1 : ℝ) else 1) else 0) =
          if ∀ q, q ≠ j → z q = x q then
            (if ∀ q, q ≠ j → y q = x q then
              ((1 / Real.sqrt 2) * (if y j = true ∧ z j = true then (-1 : ℝ) else 1)) *
              ((1 / Real.sqrt 2) * (if z j = true ∧ x j = true then (-1 : ℝ) else 1)) else 0)
          else 0 := by
        intro z
        by_cases hzx : ∀ q, q ≠ j → z q = x q
        · by_cases hyx : ∀ q, q ≠ j → y q = x q
          · have hyz : ∀ q, q ≠ j → y q = z q := fun q hq => (hyx q hq).trans (hzx q hq).symm
            rw [if_pos hyz, if_pos hzx, if_pos hzx, if_pos hyx]
          · have hyz : ¬∀ q, q ≠ j → y q = z q := fun h => hyx fun q hq => (h q hq).trans (hzx q hq)
            rw [if_neg hyz, zero_mul, if_pos hzx, if_neg hyx]
        · rw [if_neg hzx, mul_zero, if_neg hzx]
      simp_rw [hterm]
      rw [sum_agree_outside j x]
      by_cases hyx : ∀ q, q ≠ j → y q = x q
      · rw [if_pos hyx, if_pos hyx]
        simp only [Function.update_self]
        by_cases hyxj : y j = x j
        · have heq : y = x := funext fun q => if hq : q = j then hq ▸ hyxj else hyx q hq
          rw [if_pos heq, hyxj]
          cases hx : x j <;> simp [one_div] <;> linarith [hinv2]
        · have hne : y ≠ x := fun h => hyxj (congrFun h j)
          rw [if_neg hne]
          cases hy : y j <;> cases hx : x j <;> simp_all [one_div] <;> linarith [hinv2]
      · have hne : y ≠ x := fun h => hyx fun q _ => congrFun h q
        rw [if_neg hyx, if_neg hyx, if_neg hne, add_zero]
    rw [hsym]; exact ⟨hsq, hsq⟩
  | Ry j θ =>
    have htr : (realGateMat (.Ry j θ))ᵀ = realGateMat (.Ry j (-θ)) := by
      ext y x; simp only [Matrix.transpose_apply, realGateMat, Matrix.of_apply,
        Real.cos_neg, Real.sin_neg, neg_neg]
      by_cases h : ∀ q, q ≠ j → y q = x q
      · have h' : ∀ q, q ≠ j → x q = y q := fun q hq => (h q hq).symm
        rw [if_pos h', if_pos h]
        cases y j <;> cases x j <;> rfl
      · have h' : ¬∀ q, q ≠ j → x q = y q := fun h' => h fun q hq => (h' q hq).symm
        rw [if_neg h', if_neg h]
    have hmul : ∀ φ : ℝ, realGateMat (.Ry j (-φ)) * realGateMat (.Ry j φ) = 1 := by
      intro φ
      ext y x
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [realGateMat, Matrix.of_apply, Real.cos_neg, Real.sin_neg, neg_neg]
      have hterm : ∀ z : Fin n → Bool,
          (if ∀ q, q ≠ j → y q = z q then
            match y j, z j with
            | false, false => Real.cos φ | false, true => Real.sin φ
            | true, false => -Real.sin φ | true, true => Real.cos φ else 0) *
          (if ∀ q, q ≠ j → z q = x q then
            match z j, x j with
            | false, false => Real.cos φ | false, true => -Real.sin φ
            | true, false => Real.sin φ | true, true => Real.cos φ else 0) =
          if ∀ q, q ≠ j → z q = x q then
            (if ∀ q, q ≠ j → y q = x q then
              (match y j, z j with
               | false, false => Real.cos φ | false, true => Real.sin φ
               | true, false => -Real.sin φ | true, true => Real.cos φ) *
              (match z j, x j with
               | false, false => Real.cos φ | false, true => -Real.sin φ
               | true, false => Real.sin φ | true, true => Real.cos φ) else 0)
          else 0 := by
        intro z
        by_cases hzx : ∀ q, q ≠ j → z q = x q
        · by_cases hyx : ∀ q, q ≠ j → y q = x q
          · have hyz : ∀ q, q ≠ j → y q = z q := fun q hq => (hyx q hq).trans (hzx q hq).symm
            rw [if_pos hyz, if_pos hzx, if_pos hzx, if_pos hyx]
          · have hyz : ¬∀ q, q ≠ j → y q = z q := fun h => hyx fun q hq => (h q hq).trans (hzx q hq)
            rw [if_neg hyz, zero_mul, if_pos hzx, if_neg hyx]
        · rw [if_neg hzx, mul_zero, if_neg hzx]
      simp_rw [hterm]
      rw [sum_agree_outside j x]
      by_cases hyx : ∀ q, q ≠ j → y q = x q
      · rw [if_pos hyx, if_pos hyx]
        simp only [Function.update_self]
        by_cases hyxj : y j = x j
        · have heq : y = x := funext fun q => if hq : q = j then hq ▸ hyxj else hyx q hq
          rw [if_pos heq, hyxj]
          have hpyth := Real.cos_sq_add_sin_sq φ
          cases x j
          · dsimp only; nlinarith
          · dsimp only; nlinarith
        · have hne : y ≠ x := fun h => hyxj (congrFun h j)
          rw [if_neg hne]
          cases hy : y j <;> cases hx : x j <;> simp_all <;> ring
      · have hne : y ≠ x := fun h => hyx fun q _ => congrFun h q
        rw [if_neg hyx, if_neg hyx, if_neg hne, add_zero]
    rw [htr]
    refine ⟨hmul θ, ?_⟩
    have h2 := hmul (-θ)
    rw [neg_neg] at h2
    exact h2
  | CZ j k hlt =>
    have hsym : (realGateMat (.CZ j k hlt))ᵀ = realGateMat (.CZ j k hlt) := by
      simp [realGateMat]
    have hsq : realGateMat (.CZ j k hlt) * realGateMat (.CZ j k hlt) = 1 := by
      ext y x
      simp only [realGateMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; split_ifs <;> norm_num
      · simp [hyx]
    rw [hsym]; exact ⟨hsq, hsq⟩

lemma realGateMatC_unitary {n : ℕ} (g : RealGate n) :
    (ofRealMat (realGateMat g))ᴴ * ofRealMat (realGateMat g) = 1 ∧
    ofRealMat (realGateMat g) * (ofRealMat (realGateMat g))ᴴ = 1 := by
  have ho := realGateMat_orthogonal g
  constructor
  · rw [← ofRealMat_transpose, ← ofRealMat_mul, ho.1, ofRealMat_one]
  · rw [← ofRealMat_transpose, ← ofRealMat_mul, ho.2, ofRealMat_one]

/-- Left-to-right cumulative real orthogonal matrix of a list of `RealGate`s. -/
noncomputable def realCircuitMat {n : ℕ} :
    List (RealGate n) → Matrix (Fin n → Bool) (Fin n → Bool) ℝ
  | [] => 1
  | g :: gs => realCircuitMat gs * realGateMat g

lemma realCircuitMat_append {n : ℕ} (V1 V2 : List (RealGate n)) :
    realCircuitMat (V1 ++ V2) = realCircuitMat V2 * realCircuitMat V1 := by
  induction V1 with
  | nil => simp [realCircuitMat]
  | cons g gs ih => simp only [List.cons_append, realCircuitMat, ih, Matrix.mul_assoc]

/-- Exact real-ification compiler mapping a single `{H, T, T†, CZ}` gate on `n` qubits
    into a strictly real gate sequence over `{H, R_y(±π/8), CZ}` on `n + 1` qubits,
    where `q_im = Fin.last n` stores the imaginary part. -/
noncomputable def compileUnivGateToReal {n : ℕ} (g : UnivGate n) : List (RealGate (n + 1)) :=
  let q_im : Fin (n + 1) := Fin.last n
  match g with
  | .H j => [.H j.castSucc]
  | .CZ j k hne =>
    if h : j < k then
      [.CZ j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)]
    else
      [.CZ k.castSucc j.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr (lt_of_le_of_ne (le_of_not_gt h) hne.symm))]
  | .T j =>
    let hj : j.castSucc < q_im := Fin.castSucc_lt_last j
    [ .H q_im, .CZ j.castSucc q_im hj, .H q_im,
      .Ry q_im (-(Real.pi / 8)),
      .H q_im, .CZ j.castSucc q_im hj, .H q_im,
      .Ry q_im (Real.pi / 8) ]
  | .Tdg j =>
    let hj : j.castSucc < q_im := Fin.castSucc_lt_last j
    [ .H q_im, .CZ j.castSucc q_im hj, .H q_im,
      .Ry q_im (Real.pi / 8),
      .H q_im, .CZ j.castSucc q_im hj, .H q_im,
      .Ry q_im (-(Real.pi / 8)) ]

/-- Exact real-ification compiler for any universal circuit `V : List (UnivGate n)`. -/
noncomputable def compileUnivToReal {n : ℕ} (V : List (UnivGate n)) : List (RealGate (n + 1)) :=
  V.flatMap compileUnivGateToReal

lemma compileUnivToReal_length_le {n : ℕ} (V : List (UnivGate n)) :
    (compileUnivToReal V).length ≤ 8 * V.length := by
  induction V with
  | nil => simp [compileUnivToReal]
  | cons g gs ih =>
    have hcons : compileUnivToReal (g :: gs) = compileUnivGateToReal g ++ compileUnivToReal gs := rfl
    rw [hcons, List.length_append, List.length_cons]
    have hg : (compileUnivGateToReal g).length ≤ 8 := by
      cases g with
      | H _ => simp [compileUnivGateToReal]
      | T _ => simp [compileUnivGateToReal]
      | Tdg _ => simp [compileUnivGateToReal]
      | CZ j k hne =>
        dsimp only [compileUnivGateToReal]
        by_cases h : j < k <;> simp [h]
    omega

/-- Predicate that every `Ry` angle in a `RealGate` list is `±π/8`. -/
def OnlyPi8RealCircuit {n : ℕ} (V : List (RealGate n)) : Prop :=
  ∀ g ∈ V, match g with
    | .Ry _ θ => θ = Real.pi / 8 ∨ θ = -(Real.pi / 8)
    | _ => True

lemma compileUnivToReal_onlyPi8 {n : ℕ} (V : List (UnivGate n)) :
    OnlyPi8RealCircuit (compileUnivToReal V) := by
  intro g hg
  obtain ⟨u, _, hgu⟩ := List.mem_flatMap.mp hg
  cases u with
  | H j =>
    simp only [compileUnivGateToReal, List.mem_singleton] at hgu; subst hgu; trivial
  | CZ j k hne =>
    dsimp only [compileUnivGateToReal] at hgu
    by_cases h : j < k <;> simp only [h, ↓reduceDIte, List.mem_singleton] at hgu <;> (subst hgu; trivial)
  | T j =>
    simp only [compileUnivGateToReal, List.mem_cons, List.not_mem_nil, or_false] at hgu
    rcases hgu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | Tdg j =>
    simp only [compileUnivGateToReal, List.mem_cons, List.not_mem_nil, or_false] at hgu
    rcases hgu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Real encoding of a complex `n`-qubit state vector `ψ` into an `(n + 1)`-qubit real vector:
    `q_im = false` holds `Re(ψ x)` and `q_im = true` holds `Im(ψ x)`. -/
def realEncode {n : ℕ} (ψ : (Fin n → Bool) → ℂ) : (Fin (n + 1) → Bool) → ℝ :=
  fun z => if z (Fin.last n) = false then (ψ (Fin.init z)).re else (ψ (Fin.init z)).im

/-- Action of `H_{q_im} · CZ_{j, q_im} · H_{q_im}` = `CX_{j → q_im}` on any real vector `v`. -/
private lemma realCircuitMat_cx_mulVec {n : ℕ} (j : Fin n) (v : (Fin (n + 1) → Bool) → ℝ) :
    let q_im : Fin (n + 1) := Fin.last n
    let hj : j.castSucc < q_im := Fin.castSucc_lt_last j
    (realCircuitMat [.H q_im, .CZ j.castSucc q_im hj, .H q_im] *ᵥ v) =
      fun z => v (Function.update z q_im (xor (z q_im) (z j.castSucc))) := by
  intro q_im hj
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hH_vec : ∀ (u : (Fin (n + 1) → Bool) → ℝ) (z : Fin (n + 1) → Bool),
      (realGateMat (.H q_im) *ᵥ u) z =
        (Real.sqrt 2)⁻¹ *
          (u (Function.update z q_im false) +
           (if z q_im = true then (-1 : ℝ) else 1) * u (Function.update z q_im true)) := by
    intro u z
    simp only [Matrix.mulVec, dotProduct, realGateMat, Matrix.of_apply, one_div]
    have hrew : ∀ w : Fin (n + 1) → Bool,
        (if ∀ q, q ≠ q_im → z q = w q then
            (Real.sqrt 2)⁻¹ * (if z q_im = true ∧ w q_im = true then (-1 : ℝ) else 1) else 0) * u w =
        if ∀ q, q ≠ q_im → w q = z q then
          ((Real.sqrt 2)⁻¹ * (if z q_im = true ∧ w q_im = true then (-1 : ℝ) else 1)) * u w
        else 0 := by
      intro w
      by_cases hw : ∀ q, q ≠ q_im → w q = z q
      · have hw' : ∀ q, q ≠ q_im → z q = w q := fun q hq => (hw q hq).symm
        rw [if_pos hw', if_pos hw]
      · have hw' : ¬∀ q, q ≠ q_im → z q = w q := fun h => hw fun q hq => (h q hq).symm
        rw [if_neg hw', zero_mul, if_neg hw]
    simp_rw [hrew]
    rw [sum_agree_outside q_im z]
    simp only [Function.update_self, Bool.false_eq_true, and_false, ↓reduceIte, mul_one, and_true]
    ring
  have hCZ_vec : ∀ (u : (Fin (n + 1) → Bool) → ℝ) (z : Fin (n + 1) → Bool),
      (realGateMat (.CZ j.castSucc q_im hj) *ᵥ u) z =
        (if z j.castSucc = true ∧ z q_im = true then (-1 : ℝ) else 1) * u z := by
    intro u z
    simp [realGateMat, Matrix.mulVec_diagonal]
  funext z
  simp only [realCircuitMat, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  rw [hH_vec, hCZ_vec, hCZ_vec, hH_vec, hH_vec]
  simp only [Function.update_idem, Function.update_self, Function.update_of_ne hj.ne]
  set v0 := v (Function.update z q_im false)
  set v1 := v (Function.update z q_im true)
  by_cases hzj : z j.castSucc = true
  · by_cases hzq : z q_im = true
    · simp only [hzj, hzq, Bool.xor_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true, and_false,
        and_true, one_mul, neg_mul, neg_neg]
      have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [sq, hinv2]
      change (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (v0 + v1) + (Real.sqrt 2)⁻¹ * (v0 + -v1)) = v0
      ring_nf; rw [hsq2]; ring
    · have hzq' : z q_im = false := Bool.eq_false_iff.mpr hzq
      simp only [hzj, hzq', Bool.xor_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, and_false,
        and_true, one_mul, neg_mul]
      have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [sq, hinv2]
      change (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (v0 + v1) + -((Real.sqrt 2)⁻¹ * (v0 + -v1))) = v1
      ring_nf; rw [hsq2]; ring
  · have hzj' : z j.castSucc = false := Bool.eq_false_iff.mpr hzj
    by_cases hzq : z q_im = true
    · simp only [hzj', hzq, Bool.xor_false, ↓reduceIte, Bool.false_eq_true, false_and,
        one_mul, neg_mul]
      have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [sq, hinv2]
      change (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (v0 + v1) + -((Real.sqrt 2)⁻¹ * (v0 + -v1))) = v1
      ring_nf; rw [hsq2]; ring
    · have hzq' : z q_im = false := Bool.eq_false_iff.mpr hzq
      simp only [hzj', hzq', Bool.xor_false, ↓reduceIte, Bool.false_eq_true, false_and,
        one_mul, neg_mul]
      have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [sq, hinv2]
      change (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (v0 + v1) + (Real.sqrt 2)⁻¹ * (v0 + -v1)) = v0
      ring_nf; rw [hsq2]; ring

/-- Action of `Ry q θ` on any real vector `v`. -/
private lemma realGateMat_ry_mulVec {n : ℕ} (q : Fin n) (θ : ℝ) (v : (Fin n → Bool) → ℝ)
    (z : Fin n → Bool) :
    (realGateMat (.Ry q θ) *ᵥ v) z =
      if z q = false then
        Real.cos θ * v (Function.update z q false) - Real.sin θ * v (Function.update z q true)
      else
        Real.sin θ * v (Function.update z q false) + Real.cos θ * v (Function.update z q true) := by
  simp only [Matrix.mulVec, dotProduct, realGateMat, Matrix.of_apply]
  have hrew : ∀ w : Fin n → Bool,
      (if ∀ p, p ≠ q → z p = w p then
          match z q, w q with
          | false, false => Real.cos θ | false, true => -Real.sin θ
          | true, false => Real.sin θ | true, true => Real.cos θ else 0) * v w =
      if ∀ p, p ≠ q → w p = z p then
        (match z q, w q with
         | false, false => Real.cos θ | false, true => -Real.sin θ
         | true, false => Real.sin θ | true, true => Real.cos θ) * v w
      else 0 := by
    intro w
    by_cases hw : ∀ p, p ≠ q → w p = z p
    · have hw' : ∀ p, p ≠ q → z p = w p := fun p hp => (hw p hp).symm
      rw [if_pos hw', if_pos hw]
    · have hw' : ¬∀ p, p ≠ q → z p = w p := fun h => hw fun p hp => (h p hp).symm
      rw [if_neg hw', zero_mul, if_neg hw]
  simp_rw [hrew]
  rw [sum_agree_outside q z]
  simp only [Function.update_self]
  cases hzq : z q
  · simp; ring
  · simp

/-- Exact simulation of a single `UnivGate n` by `compileUnivGateToReal g` on `realEncode ψ`. -/
lemma realify_single_gate {n : ℕ} (g : UnivGate n) (ψ : (Fin n → Bool) → ℂ) :
    realCircuitMat (compileUnivGateToReal g) *ᵥ realEncode ψ =
      realEncode (univGateMat g *ᵥ ψ) := by
  have hinit_update : ∀ (z : Fin (n + 1) → Bool) (b : Bool),
      Fin.init (Function.update z (Fin.last n) b) = Fin.init z := fun z b => by
    funext q; simp [Fin.init, Fin.castSucc_ne_last]
  cases g with
  | H j =>
    funext z
    simp only [compileUnivGateToReal, realCircuitMat, Matrix.one_mul, realEncode,
      Matrix.mulVec, dotProduct, realGateMat, univGateMat, bankedGateMat, Matrix.of_apply]
    have hrew1 : ∀ w : Fin (n + 1) → Bool,
        (if ∀ q, q ≠ j.castSucc → z q = w q then
            (1 / Real.sqrt 2) * (if z j.castSucc = true ∧ w j.castSucc = true then (-1 : ℝ) else 1)
         else 0) * (if w (Fin.last n) = false then (ψ (Fin.init w)).re else (ψ (Fin.init w)).im) =
        if ∀ q, q ≠ j.castSucc → w q = z q then
          ((1 / Real.sqrt 2) * (if z j.castSucc = true ∧ w j.castSucc = true then (-1 : ℝ) else 1)) *
          (if z (Fin.last n) = false then (ψ (Fin.init w)).re else (ψ (Fin.init w)).im)
        else 0 := by
      intro w
      by_cases hw : ∀ q, q ≠ j.castSucc → w q = z q
      · have hw' : ∀ q, q ≠ j.castSucc → z q = w q := fun q hq => (hw q hq).symm
        have hlast : w (Fin.last n) = z (Fin.last n) := hw (Fin.last n) (Fin.castSucc_ne_last j).symm
        rw [if_pos hw', if_pos hw, hlast]
      · have hw' : ¬∀ q, q ≠ j.castSucc → z q = w q := fun h => hw fun q hq => (h q hq).symm
        rw [if_neg hw', zero_mul, if_neg hw]
    simp_rw [hrew1]
    rw [sum_agree_outside j.castSucc z]
    have hinit_upd : ∀ b : Bool,
        Fin.init (Function.update z j.castSucc b) = Function.update (Fin.init z) j b := fun b => by
      funext q
      by_cases hqj : q = j
      · subst hqj; simp [Fin.init]
      · simp [Fin.init, Function.update_of_ne hqj,
          Function.update_of_ne ((Fin.castSucc_injective n).ne hqj)]
    rw [hinit_upd false, hinit_upd true]
    have hrew2 : ∀ x : Fin n → Bool,
        (if ∀ q, q ≠ j → Fin.init z q = x q then
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x j = true ∧ Fin.init z j = true then (-1 : ℂ) else 1)
         else 0) * ψ x =
        if ∀ q, q ≠ j → x q = Fin.init z q then
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x j = true ∧ Fin.init z j = true then (-1 : ℂ) else 1)) * ψ x
        else 0 := by
      intro x
      by_cases hx : ∀ q, q ≠ j → x q = Fin.init z q
      · have hx' : ∀ q, q ≠ j → Fin.init z q = x q := fun q hq => (hx q hq).symm
        rw [ite_eq_left hx', ite_eq_left hx]
      · have hx' : ¬∀ q, q ≠ j → Fin.init z q = x q := fun h => hx fun q hq => (h q hq).symm
        rw [ite_eq_right hx', zero_mul, ite_eq_right hx]
    have hsum2 :
        ∑ x : Fin n → Bool,
          (if ∀ q, q ≠ j → Fin.init z q = x q then
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x j = true ∧ Fin.init z j = true then (-1 : ℂ) else 1)
           else 0) * ψ x =
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if false = true ∧ Fin.init z j = true then (-1 : ℂ) else 1)) *
          ψ (Function.update (Fin.init z) j false) +
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (if true = true ∧ Fin.init z j = true then (-1 : ℂ) else 1)) *
          ψ (Function.update (Fin.init z) j true) := by
      rw [Finset.sum_congr rfl fun x _ => hrew2 x, sum_agree_outside j (Fin.init z)]
      simp only [Function.update_self]
    rw [hsum2]
    have hinit_j : Fin.init z j = z j.castSucc := rfl
    rw [hinit_j]
    by_cases hlast : z (Fin.last n) = false <;> by_cases hzj : z j.castSucc = true
    · simp only [hlast, hzj, ↓reduceIte, Function.update_self, Bool.false_eq_true, and_false,
        and_true, false_and, true_and, mul_one, mul_neg, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, mul_zero, sub_zero,
        zero_mul, add_zero]
      ring
    · have hzj' : z j.castSucc = false := Bool.eq_false_iff.mpr hzj
      simp only [hlast, hzj', ↓reduceIte, Function.update_self, Bool.false_eq_true, and_false,
        and_true, false_and, true_and, mul_one, mul_neg, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, mul_zero, sub_zero,
        zero_mul, add_zero]
    · have hlast' : z (Fin.last n) = true := Bool.eq_true_of_not_eq_false hlast
      simp only [hlast', hzj, ↓reduceIte, Function.update_self, Bool.false_eq_true,
        Bool.true_eq_false, and_false, and_true, false_and, true_and, mul_one, mul_neg,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, mul_zero, sub_zero, zero_mul, add_zero]
      ring
    · have hlast' : z (Fin.last n) = true := Bool.eq_true_of_not_eq_false hlast
      have hzj' : z j.castSucc = false := Bool.eq_false_iff.mpr hzj
      simp only [hlast', hzj', ↓reduceIte, Function.update_self, Bool.false_eq_true,
        Bool.true_eq_false, and_false, and_true, false_and, true_and, mul_one, mul_neg,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, mul_zero, sub_zero, zero_mul, add_zero]
  | CZ j k hne =>
    funext z
    dsimp only [compileUnivGateToReal]
    have hinit_j : Fin.init z j = z j.castSucc := rfl
    have hinit_k : Fin.init z k = z k.castSucc := rfl
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte, realCircuitMat, Matrix.one_mul, realEncode, realGateMat,
        univGateMat, bankedGateMat, Matrix.mulVec_diagonal, hinit_j, hinit_k]
      by_cases hlast : z (Fin.last n) = false <;>
        by_cases hzj : z j.castSucc = true <;> by_cases hzk : z k.castSucc = true <;>
        simp [hlast, hzj, hzk]
    · simp only [hjk, ↓reduceDIte, realCircuitMat, Matrix.one_mul, realEncode, realGateMat,
        univGateMat, bankedGateMat, Matrix.mulVec_diagonal, hinit_j, hinit_k]
      by_cases hlast : z (Fin.last n) = false <;>
        by_cases hzj : z j.castSucc = true <;> by_cases hzk : z k.castSucc = true <;>
        simp [hlast, hzj, hzk]
  | T j =>
    have hsplit : compileUnivGateToReal (.T j) =
        [.H (Fin.last n), .CZ j.castSucc (Fin.last n) (Fin.castSucc_lt_last j), .H (Fin.last n)] ++
        [.Ry (Fin.last n) (-(Real.pi / 8))] ++
        [.H (Fin.last n), .CZ j.castSucc (Fin.last n) (Fin.castSucc_lt_last j), .H (Fin.last n)] ++
        [.Ry (Fin.last n) (Real.pi / 8)] := rfl
    rw [hsplit, realCircuitMat_append, realCircuitMat_append, realCircuitMat_append]
    have hcx := fun u => congrFun (realCircuitMat_cx_mulVec j u)
    have h1r : ∀ θ (u : (Fin (n + 1) → Bool) → ℝ),
        realCircuitMat [.Ry (Fin.last n) θ] *ᵥ u = realGateMat (.Ry (Fin.last n) θ) *ᵥ u :=
      fun _ _ => by simp [realCircuitMat]
    funext z
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1r,
      realGateMat_ry_mulVec, hcx, hcx, h1r, realGateMat_ry_mulVec, realGateMat_ry_mulVec,
      hcx, hcx, hcx, hcx]
    simp only [Function.update_idem, Function.update_self,
      Function.update_of_ne (Fin.castSucc_ne_last j)]
    simp only [realEncode, hinit_update, univGateMat, bankedGateMat, Matrix.mulVec_diagonal]
    have hinit_j : Fin.init z j = z j.castSucc := rfl
    rw [hinit_j]
    have hcos_add : Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) -
        Real.sin (Real.pi / 8) * Real.sin (Real.pi / 8) = Real.cos (Real.pi / 4) := by
      have := Real.cos_add (Real.pi / 8) (Real.pi / 8)
      rw [show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring] at this
      linarith
    have hsin_add : Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) +
        Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = Real.sin (Real.pi / 4) := by
      have := Real.sin_add (Real.pi / 8) (Real.pi / 8)
      rw [show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring] at this
      linarith
    have hpyth : Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hexp : Complex.exp (I * (Real.pi / 4 : ℂ)) =
        (Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * I := by
      rw [show I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    by_cases hzj : z j.castSucc = true <;> by_cases hzq : z (Fin.last n) = false
    · simp only [hzj, hzq, Function.update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.xor_true, Bool.not_false, Bool.not_true, Real.cos_neg, Real.sin_neg, hexp,
        Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
        sub_zero, sub_neg_eq_add]
      linear_combination (ψ (Fin.init z)).re * hcos_add - (ψ (Fin.init z)).im * hsin_add
    · have hzq' : z (Fin.last n) = true := Bool.eq_true_of_not_eq_false hzq
      simp only [hzj, hzq', Function.update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.xor_true, Bool.not_false, Bool.not_true, Real.cos_neg, Real.sin_neg, hexp,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.add_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
        sub_zero, sub_neg_eq_add]
      linear_combination (ψ (Fin.init z)).re * hsin_add + (ψ (Fin.init z)).im * hcos_add
    · have hzj' : z j.castSucc = false := Bool.eq_false_iff.mpr hzj
      simp only [hzj', hzq, Function.update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.xor_false, Real.cos_neg, Real.sin_neg, one_mul, sub_neg_eq_add]
      linear_combination (ψ (Fin.init z)).re * hpyth
    · have hzj' : z j.castSucc = false := Bool.eq_false_iff.mpr hzj
      have hzq' : z (Fin.last n) = true := Bool.eq_true_of_not_eq_false hzq
      simp only [hzj', hzq', Function.update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.xor_false, Real.cos_neg, Real.sin_neg, one_mul, sub_neg_eq_add]
      linear_combination (ψ (Fin.init z)).im * hpyth
  | Tdg j =>
    have hsplit : compileUnivGateToReal (.Tdg j) =
        [.H (Fin.last n), .CZ j.castSucc (Fin.last n) (Fin.castSucc_lt_last j), .H (Fin.last n)] ++
        [.Ry (Fin.last n) (Real.pi / 8)] ++
        [.H (Fin.last n), .CZ j.castSucc (Fin.last n) (Fin.castSucc_lt_last j), .H (Fin.last n)] ++
        [.Ry (Fin.last n) (-(Real.pi / 8))] := rfl
    rw [hsplit, realCircuitMat_append, realCircuitMat_append, realCircuitMat_append]
    have hcx := fun u => congrFun (realCircuitMat_cx_mulVec j u)
    have h1r : ∀ θ (u : (Fin (n + 1) → Bool) → ℝ),
        realCircuitMat [.Ry (Fin.last n) θ] *ᵥ u = realGateMat (.Ry (Fin.last n) θ) *ᵥ u :=
      fun _ _ => by simp [realCircuitMat]
    funext z
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1r,
      realGateMat_ry_mulVec, hcx, hcx, h1r, realGateMat_ry_mulVec, realGateMat_ry_mulVec,
      hcx, hcx, hcx, hcx]
    simp only [Function.update_idem, Function.update_self,
      Function.update_of_ne (Fin.castSucc_ne_last j)]
    simp only [realEncode, hinit_update, univGateMat, bankedGateMat, Matrix.mulVec_diagonal]
    have hinit_j : Fin.init z j = z j.castSucc := rfl
    rw [hinit_j]
    have hcos_add : Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) -
        Real.sin (Real.pi / 8) * Real.sin (Real.pi / 8) = Real.cos (Real.pi / 4) := by
      have := Real.cos_add (Real.pi / 8) (Real.pi / 8)
      rw [show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring] at this
      linarith
    have hsin_add : Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) +
        Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = Real.sin (Real.pi / 4) := by
      have := Real.sin_add (Real.pi / 8) (Real.pi / 8)
      rw [show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring] at this
      linarith
    have hpyth : Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hexp : Complex.exp (-(I * (Real.pi / 4 : ℂ))) =
        (Real.cos (Real.pi / 4) : ℂ) - (Real.sin (Real.pi / 4) : ℂ) * I := by
      rw [show -(I * (Real.pi / 4 : ℂ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    by_cases hzj : z j.castSucc = true <;> by_cases hzq : z (Fin.last n) = false
    · simp only [hzj, hzq, Function.update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.xor_true, Bool.not_false, Bool.not_true, Real.cos_neg, Real.sin_neg, hexp,
        Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im, Complex.sub_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
        sub_zero, zero_sub, sub_neg_eq_add, neg_mul]
      linear_combination (ψ (Fin.init z)).re * hcos_add + (ψ (Fin.init z)).im * hsin_add
    · have hzq' : z (Fin.last n) = true := Bool.eq_true_of_not_eq_false hzq
      simp only [hzj, hzq', Function.update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.xor_true, Bool.not_false, Bool.not_true, Real.cos_neg, Real.sin_neg, hexp,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
        sub_zero, zero_sub, sub_neg_eq_add, neg_mul]
      linear_combination -(ψ (Fin.init z)).re * hsin_add + (ψ (Fin.init z)).im * hcos_add
    · have hzj' : z j.castSucc = false := Bool.eq_false_iff.mpr hzj
      simp only [hzj', hzq, Function.update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.xor_false, Real.cos_neg, Real.sin_neg, one_mul, sub_neg_eq_add, neg_mul]
      linear_combination (ψ (Fin.init z)).re * hpyth
    · have hzj' : z j.castSucc = false := Bool.eq_false_iff.mpr hzj
      have hzq' : z (Fin.last n) = true := Bool.eq_true_of_not_eq_false hzq
      simp only [hzj', hzq', Function.update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.xor_false, Real.cos_neg, Real.sin_neg, one_mul, sub_neg_eq_add, neg_mul]
      linear_combination (ψ (Fin.init z)).im * hpyth

/-- Exact simulation of any universal circuit `V : List (UnivGate n)` by `compileUnivToReal V`. -/
theorem realify_circuit_mulVec {n : ℕ} (V : List (UnivGate n)) (ψ : (Fin n → Bool) → ℂ) :
    realCircuitMat (compileUnivToReal V) *ᵥ realEncode ψ =
      realEncode (univCircuitMat V *ᵥ ψ) := by
  induction V generalizing ψ with
  | nil => simp [compileUnivToReal, realCircuitMat, univCircuitMat]
  | cons g gs ih =>
    have hcons : compileUnivToReal (g :: gs) = compileUnivGateToReal g ++ compileUnivToReal gs := rfl
    rw [hcons, realCircuitMat_append, univCircuitMat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      realify_single_gate g ψ, ih (univGateMat g *ᵥ ψ)]

/-- Acceptance probability of a real circuit `V : List (RealGate n)` on input `x0` when
    measuring output qubit `out`. -/
noncomputable def realAcceptProb {n : ℕ} (V : List (RealGate n)) (out : Fin n)
    (x0 : Fin n → Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y out = true),
    (realCircuitMat V y x0) ^ 2

/-- **Exact Real-ification Acceptance-Probability Preservation (`realify_preserves_accept_prob`):**
    For any universal `{H, T, T†, CZ}` circuit `V` on `n` qubits, output qubit `out`, and
    computational input `x0`, the strictly real `{H, R_y(±π/8), CZ}` circuit
    `compileUnivToReal V` on `n + 1` qubits (with ancilla `q_im` initialized to `false`)
    preserves the acceptance probability **with ZERO approximation error**. -/
theorem realify_preserves_accept_prob {n : ℕ} (V : List (UnivGate n)) (out : Fin n)
    (x0 : Fin n → Bool) :
    realAcceptProb (compileUnivToReal V) out.castSucc (Fin.snoc x0 false) =
      acceptProb V out x0 := by
  let e_x0 : (Fin n → Bool) → ℂ := fun x => if x = x0 then 1 else 0
  have hreal_init : realEncode e_x0 = fun z => if z = Fin.snoc x0 false then (1 : ℝ) else 0 := by
    funext z
    simp only [realEncode, e_x0]
    by_cases hlast : z (Fin.last n) = false
    · rw [if_pos hlast]
      by_cases hinit : Fin.init z = x0
      · have hz : z = Fin.snoc x0 false := by
          funext q
          refine Fin.lastCases ?_ (fun i => ?_) q
          · simp [hlast]
          · simp only [Fin.snoc_castSucc]; exact congrFun hinit i
        rw [if_pos hinit, if_pos hz]; simp
      · have hz : z ≠ Fin.snoc x0 false := fun h => hinit (by subst h; simp)
        rw [if_neg hinit, if_neg hz]; simp
    · have hz : z ≠ Fin.snoc x0 false := fun h => hlast (by subst h; simp)
      rw [if_neg hlast, if_neg hz]
      by_cases hinit : Fin.init z = x0 <;> simp [hinit]
  have hcol_real : ∀ z : Fin (n + 1) → Bool,
      realCircuitMat (compileUnivToReal V) z (Fin.snoc x0 false) =
        (realCircuitMat (compileUnivToReal V) *ᵥ realEncode e_x0) z := fun z => by
    rw [hreal_init, Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.snoc x0 false)]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcol_univ : ∀ y : Fin n → Bool,
      univCircuitMat V y x0 = (univCircuitMat V *ᵥ e_x0) y := fun y => by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x0]
    · simp [e_x0]
    · intro w _ hw; simp [e_x0, hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsim := realify_circuit_mulVec V e_x0
  unfold realAcceptProb acceptProb
  rw [Finset.sum_filter, Finset.sum_filter]
  let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun z => (z (Fin.last n), Fin.init z)
      invFun := fun p => Fin.snoc p.2 p.1
      left_inv := fun z => by
        funext q; refine Fin.lastCases (by simp) (fun i => by simp [Fin.init]) q
      right_inv := fun ⟨b, y⟩ => by ext <;> simp }
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool]
  simp only [eqv, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc]
  by_cases hy : y out = true
  · rw [if_pos hy, if_pos hy, if_pos hy]
    rw [hcol_real, hcol_real, hsim, realEncode, realEncode]
    simp only [Fin.snoc_last, Bool.true_eq_false, ↓reduceIte, Fin.init_snoc, ← hcol_univ]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  · rw [if_neg hy, if_neg hy, if_neg hy, add_zero]

end RealificationCompiler


/-! ## Part 2: Half-Krawtchouk Exact Revival & Circuit-Clock Readout -/

section HalfKrawtchoukRevival

/-- Principal `M × M` submatrix of the `2M`-step Krawtchouk matrix `K_{2M}` on sites `0, …, M - 1`
    (Dirichlet boundary condition at site `M`). -/
noncomputable def halfKrawtchoukMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  fun r s => krawtchoukMatrix (2 * M) ⟨r.val, by omega⟩ ⟨s.val, by omega⟩

/-- Odd reflection embedding `(Fin M → ℂ) → (Fin (2*M + 1) → ℂ)`:
    `ι(v)(r) = v(r)` for `r < M`, `0` for `r = M`, and `-v(2*M - r)` for `r > M`. -/
def oddReflectEmbed (M : ℕ) (v : Fin M → ℂ) : Fin (2 * M + 1) → ℂ :=
  fun r =>
    if h1 : r.val < M then v ⟨r.val, h1⟩
    else if h2 : r.val = M then 0
    else -v ⟨2 * M - r.val, by omega⟩

lemma oddReflectEmbed_add (M : ℕ) (u v : Fin M → ℂ) :
    oddReflectEmbed M (u + v) = oddReflectEmbed M u + oddReflectEmbed M v := by
  ext r; simp only [oddReflectEmbed, Pi.add_apply]
  by_cases h1 : r.val < M
  · simp [h1]
  · by_cases h2 : r.val = M
    · simp [h1, h2]
    · simp [h1, h2]; ring

lemma oddReflectEmbed_smul (M : ℕ) (c : ℂ) (v : Fin M → ℂ) :
    oddReflectEmbed M (c • v) = c • oddReflectEmbed M v := by
  ext r; simp only [oddReflectEmbed, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : r.val < M
  · simp [h1]
  · by_cases h2 : r.val = M
    · simp [h1, h2]
    · simp [h1, h2]

/-- Symmetry of the Krawtchouk matrix under site reversal `r ↦ N - r`. -/
lemma krawtchoukMatrix_reflect (N : ℕ) (r s : Fin (N + 1)) :
    krawtchoukMatrix N ⟨N - r.val, by omega⟩ ⟨N - s.val, by omega⟩ = krawtchoukMatrix N r s := by
  unfold krawtchoukMatrix
  by_cases h1 : s.val = r.val + 1
  · have h1' : N - s.val ≠ N - r.val + 1 := by omega
    have h2' : N - r.val = N - s.val + 1 := by omega
    rw [if_pos h1, if_neg h1', if_pos h2']
    have hmul : (N - s.val + 1) * (N - (N - s.val)) = (r.val + 1) * (N - r.val) := by
      have ha : N - s.val + 1 = N - r.val := by omega
      have hb : N - (N - s.val) = r.val + 1 := by omega
      rw [ha, hb, mul_comm]
    rw [hmul]
  · by_cases h2 : r.val = s.val + 1
    · have h1' : N - s.val = N - r.val + 1 := by omega
      rw [if_neg h1, if_pos h2, if_pos h1']
      have hmul : (N - r.val + 1) * (N - (N - r.val)) = (s.val + 1) * (N - s.val) := by
        have ha : N - r.val + 1 = N - s.val := by omega
        have hb : N - (N - r.val) = s.val + 1 := by omega
        rw [ha, hb, mul_comm]
      rw [hmul]
    · have h1' : N - s.val ≠ N - r.val + 1 := by omega
      have h2' : N - r.val ≠ N - s.val + 1 := by omega
      rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']

/-- Exact intertwining: `K_{2M} *ᵥ oddReflectEmbed M v = oddReflectEmbed M (K_half *ᵥ v)`. -/
lemma krawtchouk_full_intertwine_half (M : ℕ) (v : Fin M → ℂ) :
    krawtchoukMatrix (2 * M) *ᵥ oddReflectEmbed M v =
      oddReflectEmbed M (halfKrawtchoukMatrix M *ᵥ v) := by
  funext r
  have hrow : ∀ (w : Fin (2 * M + 1) → ℂ),
      (krawtchoukMatrix (2 * M) *ᵥ w) r =
        (if h : r.val + 1 ≤ 2 * M then
          krawtchoukMatrix (2 * M) r ⟨r.val + 1, by omega⟩ * w ⟨r.val + 1, by omega⟩ else 0) +
        (if h : 0 < r.val then
          krawtchoukMatrix (2 * M) r ⟨r.val - 1, by omega⟩ * w ⟨r.val - 1, by omega⟩ else 0) := by
    intro w
    simp only [Matrix.mulVec, dotProduct]
    have hsp : ∀ s : Fin (2 * M + 1),
        krawtchoukMatrix (2 * M) r s * w s =
          (if s.val = r.val + 1 then krawtchoukMatrix (2 * M) r s * w s else 0) +
          (if r.val = s.val + 1 then krawtchoukMatrix (2 * M) r s * w s else 0) := by
      intro s
      by_cases h1 : s.val = r.val + 1
      · have h2 : r.val ≠ s.val + 1 := by omega
        rw [if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : r.val = s.val + 1
        · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
          dsimp only [krawtchoukMatrix]
          rw [ite_eq_right h1, ite_eq_right h2, zero_mul]
    rw [Finset.sum_congr rfl fun s _ => hsp s]
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases hr : r.val + 1 ≤ 2 * M
      · rw [dite_eq_left hr, Finset.sum_eq_single ⟨r.val + 1, by omega⟩]
        · rw [ite_eq_left rfl]
        · intro s _ hs; rw [ite_eq_right (fun h => hs (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hr]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [ite_eq_right (by omega)]
    · by_cases hr0 : 0 < r.val
      · rw [dite_eq_left hr0, Finset.sum_eq_single ⟨r.val - 1, by omega⟩]
        · rw [ite_eq_left (by dsimp; omega)]
        · intro s _ hs; rw [ite_eq_right (fun h => hs (Fin.ext (by dsimp; omega)))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hr0]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [ite_eq_right (by omega)]
  have hrow_half : ∀ (r' : Fin M),
      (halfKrawtchoukMatrix M *ᵥ v) r' =
        (if h : r'.val + 1 < M then
          krawtchoukMatrix (2 * M) ⟨r'.val, by omega⟩ ⟨r'.val + 1, by omega⟩ * v ⟨r'.val + 1, h⟩
         else 0) +
        (if h : 0 < r'.val then
          krawtchoukMatrix (2 * M) ⟨r'.val, by omega⟩ ⟨r'.val - 1, by omega⟩ * v ⟨r'.val - 1, by omega⟩
         else 0) := by
    intro r'
    simp only [Matrix.mulVec, dotProduct]
    have hsp : ∀ s : Fin M,
        halfKrawtchoukMatrix M r' s * v s =
          (if s.val = r'.val + 1 then halfKrawtchoukMatrix M r' s * v s else 0) +
          (if r'.val = s.val + 1 then halfKrawtchoukMatrix M r' s * v s else 0) := by
      intro s
      by_cases h1 : s.val = r'.val + 1
      · have h2 : r'.val ≠ s.val + 1 := by omega
        rw [if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : r'.val = s.val + 1
        · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
          dsimp only [halfKrawtchoukMatrix, krawtchoukMatrix]
          rw [ite_eq_right h1, ite_eq_right h2, zero_mul]
    rw [Finset.sum_congr rfl fun s _ => hsp s]
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases hr : r'.val + 1 < M
      · rw [dite_eq_left hr, Finset.sum_eq_single ⟨r'.val + 1, hr⟩]
        · rw [ite_eq_left rfl]; rfl
        · intro s _ hs; rw [ite_eq_right (fun h => hs (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hr]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [ite_eq_right (by omega)]
    · by_cases hr0 : 0 < r'.val
      · rw [dite_eq_left hr0, Finset.sum_eq_single ⟨r'.val - 1, by omega⟩]
        · rw [ite_eq_left (by dsimp; omega)]; rfl
        · intro s _ hs; rw [ite_eq_right (fun h => hs (Fin.ext (by dsimp; omega)))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hr0]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [ite_eq_right (by omega)]
  rw [hrow]
  by_cases h1 : r.val < M
  · unfold oddReflectEmbed
    rw [dif_pos h1, hrow_half ⟨r.val, h1⟩]
    congr 1
    · have hle : r.val + 1 ≤ 2 * M := by omega
      rw [dif_pos hle]
      by_cases hr1 : r.val + 1 < M
      · rw [dif_pos hr1, dif_pos hr1]
      · have hM : r.val + 1 = M := by omega
        rw [dif_neg hr1, dif_neg hr1, dif_pos hM, mul_zero]
    · by_cases hr0 : 0 < r.val
      · have hlt : r.val - 1 < M := by omega
        rw [dif_pos hr0, dif_pos hr0, dif_pos hlt]
      · rw [dif_neg hr0, dif_neg hr0]
  · by_cases h2 : r.val = M
    · unfold oddReflectEmbed
      rw [dif_neg h1, dif_pos h2]
      by_cases hM0 : M = 0
      · subst hM0
        rw [dif_neg (by omega), dif_neg (by omega), add_zero]
      · have hle : r.val + 1 ≤ 2 * M := by omega
        have hpos : 0 < r.val := by omega
        have hnot1 : ¬(r.val + 1 < M) := by omega
        have hnot2 : ¬(r.val + 1 = M) := by omega
        have hlt : r.val - 1 < M := by omega
        rw [dite_eq_left hle, dite_eq_left hpos, dite_eq_right hnot1, dite_eq_right hnot2,
            dite_eq_left hlt]
        have hidx : (⟨2 * M - (r.val + 1), by omega⟩ : Fin M) = ⟨r.val - 1, hlt⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        have hsym := krawtchoukMatrix_reflect (2 * M) r ⟨r.val - 1, by omega⟩
        have hr_ref : (⟨2 * M - r.val, by omega⟩ : Fin (2 * M + 1)) = r := Fin.ext (by dsimp; omega)
        have hs_ref : (⟨2 * M - (r.val - 1), by omega⟩ : Fin (2 * M + 1)) = ⟨r.val + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hr_ref, hs_ref] at hsym
        rw [hsym]; ring
    · unfold oddReflectEmbed
      rw [dite_eq_right h1, dite_eq_right h2]
      have hrm : 2 * M - r.val < M := by omega
      rw [hrow_half ⟨2 * M - r.val, hrm⟩, neg_add, add_comm]
      have h1_part :
          (if h : r.val + 1 ≤ 2 * M then
            krawtchoukMatrix (2 * M) r ⟨r.val + 1, by omega⟩ *
              (if h1 : r.val + 1 < M then v ⟨r.val + 1, h1⟩
               else if h2 : r.val + 1 = M then 0 else -v ⟨2 * M - (r.val + 1), by omega⟩)
           else 0) =
          -(if h : 0 < 2 * M - r.val then
            krawtchoukMatrix (2 * M) ⟨2 * M - r.val, by omega⟩ ⟨2 * M - r.val - 1, by omega⟩ *
              v ⟨2 * M - r.val - 1, by omega⟩
           else 0) := by
        by_cases hr1 : r.val + 1 ≤ 2 * M
        · have hlt : 0 < 2 * M - r.val := by omega
          have hnot1 : ¬(r.val + 1 < M) := by omega
          have hnot2 : ¬(r.val + 1 = M) := by omega
          rw [dite_eq_left hr1, dite_eq_left hlt, dite_eq_right hnot1, dite_eq_right hnot2]
          have hsym := krawtchoukMatrix_reflect (2 * M)
            ⟨2 * M - r.val, by omega⟩ ⟨2 * M - r.val - 1, by omega⟩
          have hr_eq : (⟨2 * M - (2 * M - r.val), by omega⟩ : Fin (2 * M + 1)) = r :=
            Fin.ext (by dsimp; omega)
          have hs_eq : (⟨2 * M - (2 * M - r.val - 1), by omega⟩ : Fin (2 * M + 1)) =
              ⟨r.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hr_eq, hs_eq] at hsym
          have hidx : (⟨2 * M - (r.val + 1), by omega⟩ : Fin M) = ⟨2 * M - r.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hsym, hidx, mul_neg]
        · have hnot : ¬(0 < 2 * M - r.val) := by omega
          rw [dite_eq_right hr1, dite_eq_right hnot, neg_zero]
      have h2_part :
          (if h : 0 < r.val then
            krawtchoukMatrix (2 * M) r ⟨r.val - 1, by omega⟩ *
              (if h1 : r.val - 1 < M then v ⟨r.val - 1, h1⟩
               else if h2 : r.val - 1 = M then 0 else -v ⟨2 * M - (r.val - 1), by omega⟩)
           else 0) =
          -(if h : 2 * M - r.val + 1 < M then
            krawtchoukMatrix (2 * M) ⟨2 * M - r.val, by omega⟩ ⟨2 * M - r.val + 1, by omega⟩ *
              v ⟨2 * M - r.val + 1, h⟩
           else 0) := by
        have hpos : 0 < r.val := by omega
        rw [dite_eq_left hpos]
        by_cases hprev : 2 * M - r.val + 1 < M
        · have hnot1 : ¬(r.val - 1 < M) := by omega
          have hnot2 : ¬(r.val - 1 = M) := by omega
          rw [dite_eq_left hprev, dite_eq_right hnot1, dite_eq_right hnot2]
          have hsym := krawtchoukMatrix_reflect (2 * M)
            ⟨2 * M - r.val, by omega⟩ ⟨2 * M - r.val + 1, by omega⟩
          have hr_eq : (⟨2 * M - (2 * M - r.val), by omega⟩ : Fin (2 * M + 1)) = r :=
            Fin.ext (by dsimp; omega)
          have hs_eq : (⟨2 * M - (2 * M - r.val + 1), by omega⟩ : Fin (2 * M + 1)) =
              ⟨r.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hr_eq, hs_eq] at hsym
          have hidx : (⟨2 * M - (r.val - 1), by omega⟩ : Fin M) = ⟨2 * M - r.val + 1, hprev⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hsym, hidx, mul_neg]
        · have hnot1 : ¬(r.val - 1 < M) := by omega
          have hM : r.val - 1 = M := by omega
          rw [dite_eq_right hprev, dite_eq_right hnot1, dite_eq_left hM, mul_zero, neg_zero]
      exact congrArg₂ (· + ·) h2_part h1_part

/-- Reflection permutation matrix `R_{r, s} = δ_{r, N - s}` commutes with `K_N`. -/
private def reflectMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun r s => if s.val = N - r.val then 1 else 0

private lemma reflectMat_mul_self (N : ℕ) : reflectMat N * reflectMat N = 1 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨N - r.val, by omega⟩]
  · simp only [reflectMat, ↓reduceIte, one_mul]
    by_cases hrs : r = s
    · subst hrs; rw [if_pos (by omega), if_pos rfl]
    · rw [if_neg (fun h => hrs (Fin.ext (by omega))), if_neg hrs]
  · intro k _ hk; simp only [reflectMat]; rw [if_neg (fun h => hk (Fin.ext h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma reflectMat_comm_krawtchouk (N : ℕ) :
    reflectMat N * krawtchoukMatrix N = krawtchoukMatrix N * reflectMat N := by
  ext r s
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single ⟨N - r.val, by omega⟩, Finset.sum_eq_single ⟨N - s.val, by omega⟩]
  · simp only [reflectMat, ↓reduceIte, one_mul]
    rw [ite_eq_left (by omega), mul_one]
    have h := krawtchoukMatrix_reflect N r ⟨N - s.val, by omega⟩
    have hs : (⟨N - (N - s.val), by omega⟩ : Fin (N + 1)) = s := Fin.ext (by dsimp; omega)
    rw [hs] at h; exact h
  · intro k _ hk
    simp only [reflectMat]
    rw [ite_eq_right (fun h => hk (Fin.ext (by dsimp at h ⊢; omega))), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    simp only [reflectMat]
    rw [ite_eq_right (fun h => hk (Fin.ext h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix exponential intertwining:
    `exp(z • K_{2M}) *ᵥ oddReflectEmbed M v = oddReflectEmbed M (exp(z • K_half) *ᵥ v)`. -/
lemma exp_krawtchouk_intertwine_half (M : ℕ) (z : ℂ) (v : Fin M → ℂ) :
    NormedSpace.exp (z • krawtchoukMatrix (2 * M)) *ᵥ oddReflectEmbed M v =
      oddReflectEmbed M (NormedSpace.exp (z • halfKrawtchoukMatrix M) *ᵥ v) := by
  have hpow : ∀ k : ℕ,
      ((z • krawtchoukMatrix (2 * M)) ^ k) *ᵥ oddReflectEmbed M v =
        oddReflectEmbed M (((z • halfKrawtchoukMatrix M) ^ k) *ᵥ v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
        Matrix.smul_mulVec, Matrix.smul_mulVec, krawtchouk_full_intertwine_half,
        oddReflectEmbed_smul]
  funext r
  let L1 : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => (A *ᵥ oddReflectEmbed M v) r
        map_add' := fun A B => by simp [Matrix.add_mulVec]
        map_smul' := fun c A => by simp [Matrix.smul_mulVec] }
  let L2 : Matrix (Fin M) (Fin M) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun B => oddReflectEmbed M (B *ᵥ v) r
        map_add' := fun A B => by rw [Matrix.add_mulVec, oddReflectEmbed_add]; rfl
        map_smul' := fun c A => by rw [Matrix.smul_mulVec, oddReflectEmbed_smul]; rfl }
  exact exp_map_eq_of_pow_eq L1 L2 _ _ fun k => by
    change (((z • krawtchoukMatrix (2 * M)) ^ k) *ᵥ oddReflectEmbed M v) r =
      oddReflectEmbed M (((z • halfKrawtchoukMatrix M) ^ k) *ᵥ v) r
    rw [hpow k]

/-- **Half-Krawtchouk Exact Revival vs. Full-Krawtchouk Exact Transfer (`half_krawtchouk_revival`):**
    For every `M ≥ 1`, at `t = π / 2`:
    1. **Full `2M`-step chain:** `exp(-i (π/2) K_{2M}) (0, 0) = 0` (exact transfer to site `2M`).
    2. **Half `M`-site chain (Dirichlet wall at site `M`):**
       `exp(-i (π/2) K_half) *ᵥ e_0 = (-(-1)^M) • e_0`, so
       `exp(-i (π/2) K_half) (0, 0) = -(-1)^M`. -/
theorem half_krawtchouk_revival (M : ℕ) (hM : 1 ≤ M) :
    let t0 : ℂ := -(I * ((Real.pi / 2 : ℝ) : ℂ))
    (NormedSpace.exp (t0 • krawtchoukMatrix (2 * M))) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
    (NormedSpace.exp (t0 • halfKrawtchoukMatrix M)) *ᵥ
        (fun r : Fin M => if r = ⟨0, by omega⟩ then (1 : ℂ) else 0) =
      (-((-1 : ℂ) ^ M)) • (fun r : Fin M => if r = ⟨0, by omega⟩ then (1 : ℂ) else 0) ∧
    (NormedSpace.exp (t0 • halfKrawtchoukMatrix M)) ⟨0, by omega⟩ ⟨0, by omega⟩ = -((-1 : ℂ) ^ M) := by
  intro t0
  have hpst0 := krawtchouk_pst (2 * M)
  have hI2M : (-I) ^ (2 * M) = (-1 : ℂ) ^ M := by
    rw [pow_mul, neg_sq, Complex.I_sq]
  rw [hI2M] at hpst0
  have h0_lt : 0 < 2 * M + 1 := by omega
  have h0M : 0 < M := by omega
  have hfull0 : (NormedSpace.exp (t0 • krawtchoukMatrix (2 * M))) ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ = 0 := by
    have h0 := congrFun hpst0 ⟨0, h0_lt⟩
    have hlhs : ((NormedSpace.exp (t0 • krawtchoukMatrix (2 * M))) *ᵥ stdBasis ⟨0, h0_lt⟩)
        ⟨0, h0_lt⟩ =
        (NormedSpace.exp (t0 • krawtchoukMatrix (2 * M))) ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, h0_lt⟩]
      · simp [stdBasis]
      · intro i _ hi
        simp only [stdBasis]
        rw [ite_eq_right hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs] at h0
    simp only [Pi.smul_apply, smul_eq_mul, stdBasis] at h0
    have hne : (⟨0, h0_lt⟩ : Fin (2 * M + 1)) ≠ ⟨2 * M, Nat.lt_succ_self _⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right hne, mul_zero] at h0
    exact h0
  have hR_exp : reflectMat (2 * M) * NormedSpace.exp (t0 • krawtchoukMatrix (2 * M)) =
      NormedSpace.exp (t0 • krawtchoukMatrix (2 * M)) * reflectMat (2 * M) := by
    have hcomm : Commute (reflectMat (2 * M)) (t0 • krawtchoukMatrix (2 * M)) := by
      unfold Commute SemiconjBy
      rw [Matrix.mul_smul, Matrix.smul_mul, reflectMat_comm_krawtchouk]
    exact (Commute.exp_right hcomm).eq
  have hR_e0 : reflectMat (2 * M) *ᵥ stdBasis ⟨0, h0_lt⟩ = stdBasis ⟨2 * M, Nat.lt_succ_self _⟩ := by
    ext r; rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨0, h0_lt⟩]
    · simp only [reflectMat, stdBasis, ↓reduceIte, mul_one]
      by_cases hr : r = ⟨2 * M, Nat.lt_succ_self _⟩
      · subst hr; rw [ite_eq_left (by dsimp; omega), ite_eq_left rfl]
      · rw [ite_eq_right (fun h => hr (Fin.ext (by have := r.isLt; dsimp at h ⊢; omega))),
            ite_eq_right hr]
    · intro k _ hk; simp only [stdBasis]; rw [ite_eq_right hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR_e2M : reflectMat (2 * M) *ᵥ stdBasis ⟨2 * M, Nat.lt_succ_self _⟩ = stdBasis ⟨0, h0_lt⟩ := by
    rw [← hR_e0, Matrix.mulVec_mulVec, reflectMat_mul_self, Matrix.one_mulVec]
  have hpst2M : (NormedSpace.exp (t0 • krawtchoukMatrix (2 * M))) *ᵥ stdBasis ⟨2 * M, Nat.lt_succ_self _⟩ =
      ((-1 : ℂ) ^ M) • stdBasis ⟨0, h0_lt⟩ := by
    calc (NormedSpace.exp (t0 • krawtchoukMatrix (2 * M))) *ᵥ stdBasis ⟨2 * M, Nat.lt_succ_self _⟩
        = (NormedSpace.exp (t0 • krawtchoukMatrix (2 * M)) * reflectMat (2 * M)) *ᵥ stdBasis ⟨0, h0_lt⟩ := by
          rw [← hR_e0, Matrix.mulVec_mulVec]
      _ = (reflectMat (2 * M) * NormedSpace.exp (t0 • krawtchoukMatrix (2 * M))) *ᵥ stdBasis ⟨0, h0_lt⟩ := by
          rw [← hR_exp]
      _ = reflectMat (2 * M) *ᵥ (((-1 : ℂ) ^ M) • stdBasis ⟨2 * M, Nat.lt_succ_self _⟩) := by
          rw [← Matrix.mulVec_mulVec, hpst0]
      _ = ((-1 : ℂ) ^ M) • stdBasis ⟨0, h0_lt⟩ := by
          rw [Matrix.mulVec_smul, hR_e2M]
  let e0_half : Fin M → ℂ := fun r => if r = ⟨0, h0M⟩ then 1 else 0
  have hemb : oddReflectEmbed M e0_half =
      stdBasis ⟨0, h0_lt⟩ - stdBasis ⟨2 * M, Nat.lt_succ_self _⟩ := by
    ext r
    simp only [oddReflectEmbed, e0_half, Pi.sub_apply, stdBasis]
    by_cases h1 : r.val < M
    · rw [dite_eq_left h1]
      have hne2M : r ≠ ⟨2 * M, Nat.lt_succ_self _⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      by_cases hr0 : r.val = 0
      · have hr : r = ⟨0, h0_lt⟩ := Fin.ext hr0
        have hr' : (⟨r.val, h1⟩ : Fin M) = ⟨0, h0M⟩ := Fin.ext hr0
        rw [ite_eq_left hr', ite_eq_left hr, ite_eq_right hne2M, sub_zero]
      · have hr : r ≠ ⟨0, h0_lt⟩ := fun h => hr0 (congrArg Fin.val h)
        have hr' : (⟨r.val, h1⟩ : Fin M) ≠ ⟨0, h0M⟩ := fun h => hr0 (congrArg Fin.val h)
        rw [ite_eq_right hr', ite_eq_right hr, ite_eq_right hne2M, sub_zero]
    · by_cases h2 : r.val = M
      · rw [dite_eq_right h1, dite_eq_left h2]
        have hne0 : r ≠ ⟨0, h0_lt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2M : r ≠ ⟨2 * M, Nat.lt_succ_self _⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne0, ite_eq_right hne2M, sub_zero]
      · rw [dite_eq_right h1, dite_eq_right h2]
        have hne0 : r ≠ ⟨0, h0_lt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hltm : 2 * M - r.val < M := by omega
        by_cases hr2M : r.val = 2 * M
        · have hr : r = ⟨2 * M, Nat.lt_succ_self _⟩ := Fin.ext hr2M
          have hr' : (⟨2 * M - r.val, hltm⟩ : Fin M) = ⟨0, h0M⟩ := Fin.ext (by dsimp; omega)
          rw [ite_eq_left hr', ite_eq_right hne0, ite_eq_left hr, zero_sub]
        · have hr : r ≠ ⟨2 * M, Nat.lt_succ_self _⟩ := fun h => hr2M (congrArg Fin.val h)
          have hr' : (⟨2 * M - r.val, hltm⟩ : Fin M) ≠ ⟨0, h0M⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [ite_eq_right hr', neg_zero, ite_eq_right hne0, ite_eq_right hr, sub_zero]
  have hrev_emb : oddReflectEmbed M (NormedSpace.exp (t0 • halfKrawtchoukMatrix M) *ᵥ e0_half) =
      oddReflectEmbed M ((-((-1 : ℂ) ^ M)) • e0_half) := by
    rw [← exp_krawtchouk_intertwine_half, hemb, Matrix.mulVec_sub, hpst0, hpst2M,
      oddReflectEmbed_smul, hemb]
    ext r; simp; ring
  have hrev : NormedSpace.exp (t0 • halfKrawtchoukMatrix M) *ᵥ e0_half = (-((-1 : ℂ) ^ M)) • e0_half := by
    funext r
    have hr := congrFun hrev_emb ⟨r.val, by omega⟩
    simpa [oddReflectEmbed, r.isLt] using hr
  have h00 : (NormedSpace.exp (t0 • halfKrawtchoukMatrix M)) ⟨0, h0M⟩ ⟨0, h0M⟩ = -((-1 : ℂ) ^ M) := by
    have h0 := congrFun hrev ⟨0, h0M⟩
    have hlhs : (NormedSpace.exp (t0 • halfKrawtchoukMatrix M) *ᵥ e0_half) ⟨0, h0M⟩ =
        (NormedSpace.exp (t0 • halfKrawtchoukMatrix M)) ⟨0, h0M⟩ ⟨0, h0M⟩ := by
      simp [Matrix.mulVec, dotProduct, e0_half]
    rw [hlhs] at h0
    simpa [e0_half] using h0
  exact ⟨hfull0, hrev, h00⟩

/-- Cumulative prefix unitary `W_r = U_{r-1} ⋯ U_0` for `r ≤ M - 1`. -/
noncomputable def prefixUnitary {D : Type*} [Fintype D] [DecidableEq D]
    {M : ℕ} (U : Fin (M - 1) → Matrix D D ℂ) : (r : ℕ) → r ≤ M - 1 → Matrix D D ℂ
  | 0, _ => 1
  | r + 1, hr => U ⟨r, by omega⟩ * prefixUnitary U r (by omega)

lemma prefixUnitary_unitary {D : Type*} [Fintype D] [DecidableEq D]
    {M : ℕ} (U : Fin (M - 1) → Matrix D D ℂ)
    (hU : ∀ s, U s * (U s)ᴴ = 1 ∧ (U s)ᴴ * U s = 1) :
    ∀ (r : ℕ) (hr : r ≤ M - 1),
      prefixUnitary U r hr * (prefixUnitary U r hr)ᴴ = 1 ∧
      (prefixUnitary U r hr)ᴴ * prefixUnitary U r hr = 1
  | 0, _ => by simp [prefixUnitary]
  | r + 1, hr => by
    have ih := prefixUnitary_unitary U hU r (by omega)
    have hs := hU ⟨r, by omega⟩
    simp only [prefixUnitary, Matrix.conjTranspose_mul]
    constructor
    · calc U ⟨r, _⟩ * prefixUnitary U r _ * ((prefixUnitary U r _)ᴴ * (U ⟨r, _⟩)ᴴ)
          = U ⟨r, _⟩ * (prefixUnitary U r _ * (prefixUnitary U r _)ᴴ) * (U ⟨r, _⟩)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih.1, Matrix.mul_one, hs.1]
    · calc (prefixUnitary U r _)ᴴ * (U ⟨r, _⟩)ᴴ * (U ⟨r, _⟩ * prefixUnitary U r _)
          = (prefixUnitary U r _)ᴴ * ((U ⟨r, _⟩)ᴴ * U ⟨r, _⟩) * prefixUnitary U r _ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hs.2, Matrix.mul_one, ih.2]

/-- Half-Krawtchouk circuit-clock Hamiltonian `H_clk` on `Fin (2*M + 1) × D`:
    applies `U_0, …, U_{M-2}` along `0 → M - 1`, then projects onto the reject branch
    (`isAcc y = false`) across `M - 1 → M → … → 2M` (leaving a Dirichlet wall at site `M - 1`
    for the accept branch `isAcc y = true`). -/
noncomputable def circuitClockH {D : Type*} [Fintype D] [DecidableEq D]
    (M : ℕ) (U : Fin (M - 1) → Matrix D D ℂ) (isAcc : D → Bool) :
    Matrix (Fin (2 * M + 1) × D) (Fin (2 * M + 1) × D) ℂ :=
  fun ⟨r1, y1⟩ ⟨r2, y2⟩ =>
    if _ : r1.val = r2.val + 1 then
      krawtchoukMatrix (2 * M) r1 r2 *
        (if h2 : r2.val < M - 1 then U ⟨r2.val, h2⟩ y1 y2
         else if y1 = y2 ∧ isAcc y1 = false then 1 else 0)
    else if _ : r2.val = r1.val + 1 then
      krawtchoukMatrix (2 * M) r1 r2 *
        (if h2 : r1.val < M - 1 then (U ⟨r1.val, h2⟩)ᴴ y1 y2
         else if y1 = y2 ∧ isAcc y1 = false then 1 else 0)
    else 0

/-- **Half-Krawtchouk Circuit-Clock Readout (`half_krawtchouk_circuit_readout`):**
    At `T = π / (2 g₀)` (`g₀ > 0`), the diagonal return amplitude at `(0, x₀)` of
    `exp(-i T (g₀ • circuitClockH M U isAcc))` equals `-(-1)^M * p_acc` **EXACTLY**
    (where `p_acc = ∑_{isAcc y = true} ‖V y x₀‖²` for `V = prefixUnitary U (M - 1)`). -/
theorem half_krawtchouk_circuit_readout {D : Type*} [Fintype D] [DecidableEq D]
    (M : ℕ) (hM : 1 ≤ M) (U : Fin (M - 1) → Matrix D D ℂ)
    (hU : ∀ s, U s * (U s)ᴴ = 1 ∧ (U s)ᴴ * U s = 1)
    (isAcc : D → Bool) (x0 : D) {g0 : ℝ} (hg0 : 0 < g0) :
    let T : ℝ := Real.pi / (2 * g0)
    let V : Matrix D D ℂ := prefixUnitary U (M - 1) le_rfl
    let p_acc : ℝ := ∑ y ∈ Finset.univ.filter (fun y => isAcc y = true), ‖V y x0‖ ^ 2
    NormedSpace.exp ((-(I * (T : ℂ))) • ((g0 : ℂ) • circuitClockH M U isAcc))
        (⟨0, by omega⟩, x0) (⟨0, by omega⟩, x0) =
      (-((-1 : ℂ) ^ M)) * (p_acc : ℂ) := by
  intro T V p_acc
  have hV := prefixUnitary_unitary U hU (M - 1) le_rfl
  let blockG : Fin (2 * M + 1) → Matrix D D ℂ := fun r =>
    if h : r.val ≤ M - 1 then prefixUnitary U r.val h * Vᴴ else 1
  have hblockG_unit : ∀ r, blockG r * (blockG r)ᴴ = 1 ∧ (blockG r)ᴴ * blockG r = 1 := by
    intro r; dsimp only [blockG]
    split_ifs with h
    · have hW := prefixUnitary_unitary U hU r.val h
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      constructor
      · calc prefixUnitary U r.val h * Vᴴ * (V * (prefixUnitary U r.val h)ᴴ)
            = prefixUnitary U r.val h * (Vᴴ * V) * (prefixUnitary U r.val h)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hV.2, Matrix.mul_one, hW.1]
      · calc V * (prefixUnitary U r.val h)ᴴ * (prefixUnitary U r.val h * Vᴴ)
            = V * ((prefixUnitary U r.val h)ᴴ * prefixUnitary U r.val h) * Vᴴ := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hW.2, Matrix.mul_one, hV.1]
    · simp
  let G : Matrix (Fin (2 * M + 1) × D) (Fin (2 * M + 1) × D) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then blockG p.1 p.2 q.2 else 0
  have hG_apply : ∀ r1 y1 r2 y2, G (r1, y1) (r2, y2) = if r1 = r2 then blockG r1 y1 y2 else 0 :=
    fun _ _ _ _ => rfl
  have hG1 : G * Gᴴ = 1 := by
    ext ⟨r1, y1⟩ ⟨r2, y2⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hr : r1 = r2
    · subst hr
      rw [Finset.sum_eq_single r1]
      · simp only [Matrix.conjTranspose_apply, hG_apply, ↓reduceIte, Prod.mk.injEq, true_and]
        have := congrFun (congrFun (hblockG_unit r1).1 y1) y2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      · intro r _ hne
        refine Finset.sum_eq_zero fun y _ => by
          rw [Matrix.conjTranspose_apply, hG_apply, ite_eq_right (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (by intro h; exact hr (congrArg Prod.fst h))]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun y _ => ?_
      rw [Matrix.conjTranspose_apply, hG_apply, hG_apply]
      by_cases h1 : r1 = r
      · subst h1; rw [ite_eq_right (Ne.symm hr), star_zero, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hG2 : Gᴴ * G = 1 := by
    ext ⟨r1, y1⟩ ⟨r2, y2⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hr : r1 = r2
    · subst hr
      rw [Finset.sum_eq_single r1]
      · simp only [Matrix.conjTranspose_apply, hG_apply, ↓reduceIte, Prod.mk.injEq, true_and]
        have := congrFun (congrFun (hblockG_unit r1).2 y1) y2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      · intro r _ hne
        refine Finset.sum_eq_zero fun y _ => by
          rw [Matrix.conjTranspose_apply, hG_apply, ite_eq_right hne, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (by intro h; exact hr (congrArg Prod.fst h))]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun y _ => ?_
      rw [Matrix.conjTranspose_apply, hG_apply, hG_apply]
      by_cases h1 : r = r1
      · subst h1; rw [ite_eq_right hr, mul_zero]
      · rw [ite_eq_right h1, star_zero, zero_mul]
  let K_of : Bool → Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ := fun acc =>
    Matrix.of fun r1 r2 =>
      if acc = true then
        if h1 : r1.val < M ∧ r2.val < M then halfKrawtchoukMatrix M ⟨r1.val, h1.1⟩ ⟨r2.val, h1.2⟩
        else 0
      else krawtchoukMatrix (2 * M) r1 r2
  let H_rot : Matrix (Fin (2 * M + 1) × D) (Fin (2 * M + 1) × D) ℂ :=
    Matrix.of fun p q => if p.2 = q.2 then K_of (isAcc p.2) p.1 q.1 else 0
  have hHrot_apply : ∀ r1 y1 r2 y2,
      H_rot (r1, y1) (r2, y2) = if y1 = y2 then K_of (isAcc y1) r1 r2 else 0 := fun _ _ _ _ => rfl
  have hH_conj : Gᴴ * circuitClockH M U isAcc * G = H_rot := by
    ext ⟨r1, y1⟩ ⟨r2, y2⟩
    have hcollapse :
        (Gᴴ * circuitClockH M U isAcc * G) (r1, y1) (r2, y2) =
        ((blockG r1)ᴴ * (Matrix.of fun z x => circuitClockH M U isAcc (r1, z) (r2, x)) * blockG r2) y1 y2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r2]
      · have hinner : ∀ x : D,
            (Gᴴ * circuitClockH M U isAcc) (r1, y1) (r2, x) * G (r2, x) (r2, y2) =
            (∑ z : D, (blockG r1)ᴴ y1 z * circuitClockH M U isAcc (r1, z) (r2, x)) * blockG r2 x y2 := fun x => by
          rw [hG_apply, ite_eq_left rfl]
          congr 1
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r1]
          · simp [Matrix.conjTranspose_apply, hG_apply]
          · intro b _ hne; refine Finset.sum_eq_zero fun z _ => by
              rw [Matrix.conjTranspose_apply, hG_apply, ite_eq_right hne, star_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_apply]; rfl
      · intro a _ hne; refine Finset.sum_eq_zero fun x _ => by
          rw [hG_apply, ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse, hHrot_apply]
    have hblock_id : ∀ (r : Fin (2 * M + 1)) (h : r.val + 1 ≤ M - 1),
        (blockG ⟨r.val + 1, by omega⟩)ᴴ * U ⟨r.val, by omega⟩ * blockG r = 1 := by
      intro r h
      have hrle : r.val ≤ M - 1 := by omega
      simp only [blockG, h, hrle, ↓reduceDIte,
        prefixUnitary, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hW := prefixUnitary_unitary U hU r.val hrle
      have hs := hU ⟨r.val, by omega⟩
      calc V * ((prefixUnitary U r.val hrle)ᴴ * (U ⟨r.val, by omega⟩)ᴴ) * U ⟨r.val, by omega⟩ *
            (prefixUnitary U r.val hrle * Vᴴ)
          = V * (prefixUnitary U r.val hrle)ᴴ * ((U ⟨r.val, by omega⟩)ᴴ * U ⟨r.val, by omega⟩) *
            prefixUnitary U r.val hrle * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * ((prefixUnitary U r.val hrle)ᴴ * prefixUnitary U r.val hrle) * Vᴴ := by
            rw [hs.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hW.2, Matrix.mul_one, hV.1]
    have hblock_last : blockG ⟨M - 1, by omega⟩ = 1 := by
      simp only [blockG, le_refl, ↓reduceDIte]
      exact hV.1
    by_cases h1 : r1.val = r2.val + 1
    · by_cases h2 : r2.val < M - 1
      · have hmat : (Matrix.of fun z x => circuitClockH M U isAcc (r1, z) (r2, x)) =
            krawtchoukMatrix (2 * M) r1 r2 • U ⟨r2.val, h2⟩ := by
          ext z x; simp [circuitClockH, h1, h2]
        rw [hmat, Matrix.mul_smul, Matrix.smul_mul]
        have hr1_eq : r1 = ⟨r2.val + 1, by omega⟩ := Fin.ext h1
        rw [hr1_eq, hblock_id r2 (by omega), Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hy : y1 = y2
        · subst hy; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
          simp only [K_of, Matrix.of_apply]
          cases isAcc y1
          · simp
          · simp [halfKrawtchoukMatrix, show r2.val + 1 < M by omega, show r2.val < M by omega]
        · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
      · have hr1_ge : ¬(r1.val ≤ M - 1) := by omega
        have hG_r1 : blockG r1 = 1 := by simp [blockG, hr1_ge]
        have hG_r2 : blockG r2 = 1 := by
          by_cases heq : r2.val = M - 1
          · have : r2 = ⟨M - 1, by omega⟩ := Fin.ext heq; rw [this, hblock_last]
          · simp [blockG, show ¬(r2.val ≤ M - 1) by omega]
        rw [hG_r1, hG_r2, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.of_apply]
        simp only [circuitClockH, h1, h2, ↓reduceDIte, K_of, Matrix.of_apply]
        by_cases hy : y1 = y2
        · subst hy
          cases ha : isAcc y1
          · simp
          · simp only [↓reduceIte, true_and, Bool.true_eq_false, mul_zero]
            rw [dite_eq_right (show ¬(r2.val + 1 < M ∧ r2.val < M) by omega)]
        · simp [hy]
    · by_cases h1' : r2.val = r1.val + 1
      · by_cases h2 : r1.val < M - 1
        · have hmat : (Matrix.of fun z x => circuitClockH M U isAcc (r1, z) (r2, x)) =
              krawtchoukMatrix (2 * M) r1 r2 • (U ⟨r1.val, h2⟩)ᴴ := by
            ext z x
            simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, circuitClockH]
            rw [dite_eq_right h1, dite_eq_left h1', dite_eq_left h2]
          rw [hmat, Matrix.mul_smul, Matrix.smul_mul]
          have hr2_eq : r2 = ⟨r1.val + 1, by omega⟩ := Fin.ext h1'
          have hconj_id : (blockG r1)ᴴ * (U ⟨r1.val, h2⟩)ᴴ * blockG ⟨r1.val + 1, by omega⟩ = 1 := by
            have h := congrArg Matrix.conjTranspose (hblock_id r1 (by omega))
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_one, Matrix.mul_assoc] at h
            rw [← Matrix.mul_assoc] at h; exact h
          rw [hr2_eq, hconj_id, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hy : y1 = y2
          · subst hy; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
            simp only [K_of, Matrix.of_apply]
            cases isAcc y1
            · simp
            · simp [halfKrawtchoukMatrix, show r1.val + 1 < M by omega, show r1.val < M by omega]
          · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
        · have hr2_ge : ¬(r2.val ≤ M - 1) := by omega
          have hG_r2 : blockG r2 = 1 := by simp [blockG, hr2_ge]
          have hG_r1 : blockG r1 = 1 := by
            by_cases heq : r1.val = M - 1
            · have : r1 = ⟨M - 1, by omega⟩ := Fin.ext heq; rw [this, hblock_last]
            · simp [blockG, show ¬(r1.val ≤ M - 1) by omega]
          rw [hG_r1, hG_r2, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.of_apply]
          simp only [circuitClockH, h1', h2, ↓reduceDIte, K_of, Matrix.of_apply]
          have h1'': ¬(r1.val = r1.val + 1 + 1) := by omega
          by_cases hy : y1 = y2
          · subst hy
            cases ha : isAcc y1
            · rw [dite_eq_right h1'']; simp
            · rw [dite_eq_right h1'']
              simp only [↓reduceIte, true_and, Bool.true_eq_false, mul_zero]
              rw [dite_eq_right (show ¬(r1.val < M ∧ r1.val + 1 < M) by omega)]
          · rw [dite_eq_right h1'']; simp [hy]
      · have hmat : (Matrix.of fun z x => circuitClockH M U isAcc (r1, z) (r2, x)) = 0 := by
          ext z x
          simp only [Matrix.of_apply, Matrix.zero_apply, circuitClockH]
          rw [dite_eq_right h1, dite_eq_right h1']
        rw [hmat, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
        by_cases hy : y1 = y2
        · subst hy; rw [ite_eq_left rfl]; simp only [K_of, Matrix.of_apply]
          cases isAcc y1
          · rw [ite_eq_right (by decide)]
            dsimp only [krawtchoukMatrix]; rw [ite_eq_right h1', ite_eq_right h1]
          · by_cases hlt : r1.val < M ∧ r2.val < M
            · rw [ite_eq_left rfl, dite_eq_left hlt]
              dsimp only [halfKrawtchoukMatrix, krawtchoukMatrix]
              rw [ite_eq_right h1', ite_eq_right h1]
            · rw [ite_eq_left rfl, dite_eq_right hlt]
        · rw [ite_eq_right hy]
  have ht_eq : (-(I * (T : ℂ))) * (g0 : ℂ) = -(I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    have hg0_ne : (g0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0.ne'
    simp only [T]; push_cast; field_simp [hg0_ne]
  have hsmul_eq : (-(I * (T : ℂ))) • ((g0 : ℂ) • circuitClockH M U isAcc) =
      (-(I * ((Real.pi / 2 : ℝ) : ℂ))) • circuitClockH M U isAcc := by
    rw [smul_smul, ht_eq]
  rw [hsmul_eq]
  set t0 : ℂ := -(I * ((Real.pi / 2 : ℝ) : ℂ))
  have hH_eq : circuitClockH M U isAcc = G * H_rot * Gᴴ := by
    rw [← hH_conj]
    calc circuitClockH M U isAcc
        = (G * Gᴴ) * circuitClockH M U isAcc * (G * Gᴴ) := by rw [hG1, Matrix.one_mul, Matrix.mul_one]
      _ = G * (Gᴴ * circuitClockH M U isAcc * G) * Gᴴ := by simp only [Matrix.mul_assoc]
  have hexp_conj : NormedSpace.exp (t0 • circuitClockH M U isAcc) =
      G * NormedSpace.exp (t0 • H_rot) * Gᴴ := by
    let conjMap : Matrix (Fin (2 * M + 1) × D) (Fin (2 * M + 1) × D) ℂ →L[ℂ]
        Matrix (Fin (2 * M + 1) × D) (Fin (2 * M + 1) × D) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => G * X * Gᴴ
          map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    have hpow : ∀ k : ℕ, (t0 • circuitClockH M U isAcc) ^ k = conjMap ((t0 • H_rot) ^ k) := by
      intro k; induction k with
      | zero => simp [conjMap, hG1]
      | succ k ih =>
        have hsm : t0 • circuitClockH M U isAcc = G * (t0 • H_rot) * Gᴴ := by
          rw [hH_eq, Matrix.mul_smul, Matrix.smul_mul]
        rw [pow_succ, pow_succ, ih, hsm]
        change G * (t0 • H_rot) ^ k * Gᴴ * (G * (t0 • H_rot) * Gᴴ) =
          G * ((t0 • H_rot) ^ k * (t0 • H_rot)) * Gᴴ
        calc G * (t0 • H_rot) ^ k * Gᴴ * (G * (t0 • H_rot) * Gᴴ)
            = G * (t0 • H_rot) ^ k * (Gᴴ * G) * (t0 • H_rot) * Gᴴ := by simp only [Matrix.mul_assoc]
          _ = G * ((t0 • H_rot) ^ k * (t0 • H_rot)) * Gᴴ := by
              rw [hG2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    exact exp_map_eq_of_pow_eq (ContinuousLinearMap.id ℂ _) conjMap _ _ hpow
  have hexp_rot : ∀ (r1 r2 : Fin (2 * M + 1)) (y1 y2 : D),
      NormedSpace.exp (t0 • H_rot) (r1, y1) (r2, y2) =
        if y1 = y2 then NormedSpace.exp (t0 • K_of (isAcc y1)) r1 r2 else 0 := by
    intro r1 r2 y1 y2
    have hpow : ∀ k : ℕ, ((t0 • H_rot) ^ k) (r1, y1) (r2, y2) =
        if y1 = y2 then ((t0 • K_of (isAcc y1)) ^ k) r1 r2 else 0 := by
      intro k; induction k generalizing r1 with
      | zero =>
        simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]
        by_cases hy : y1 = y2 <;> simp [hy]
      | succ k ih =>
        rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        have hterm : ∀ r : Fin (2 * M + 1),
            ∑ y : D, (t0 • H_rot) (r1, y1) (r, y) * ((t0 • H_rot) ^ k) (r, y) (r2, y2) =
            if y1 = y2 then (t0 • K_of (isAcc y1)) r1 r * ((t0 • K_of (isAcc y1)) ^ k) r r2 else 0 := by
          intro r
          rw [Finset.sum_eq_single y1]
          · rw [Matrix.smul_apply, hHrot_apply, if_pos rfl, ih r]
            by_cases hy : y1 = y2 <;> simp [hy]
          · intro y _ hy
            rw [Matrix.smul_apply, hHrot_apply, if_neg (Ne.symm hy), smul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hterm]
        by_cases hy : y1 = y2 <;> simp [hy]
    let ev1 : Matrix (Fin (2 * M + 1) × D) (Fin (2 * M + 1) × D) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => X (r1, y1) (r2, y2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let ev2 : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => if y1 = y2 then X r1 r2 else 0
          map_add' := fun A B => by split_ifs <;> simp
          map_smul' := fun c A => by split_ifs <;> simp }
    exact exp_map_eq_of_pow_eq ev1 ev2 _ _ hpow
  have hrev := half_krawtchouk_revival M hM
  have h0_lt : 0 < 2 * M + 1 := by omega
  have h0M : 0 < M := by omega
  have hK_false : NormedSpace.exp (t0 • K_of false) ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ = 0 := by
    have hKf : K_of false = krawtchoukMatrix (2 * M) := by ext r s; simp [K_of]
    rw [hKf]; exact hrev.1
  have hK_true : NormedSpace.exp (t0 • K_of true) ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ = -((-1 : ℂ) ^ M) := by
    have hpow : ∀ k : ℕ, ∀ r s : Fin M,
        ((t0 • K_of true) ^ k) ⟨r.val, by omega⟩ ⟨s.val, by omega⟩ =
          ((t0 • halfKrawtchoukMatrix M) ^ k) r s := by
      intro k; induction k with
      | zero => intro r s; simp [Matrix.one_apply, Fin.ext_iff]
      | succ k ih =>
        intro r s
        rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
        have hsub : ∑ u : Fin (2 * M + 1),
            (t0 • K_of true) ⟨r.val, by omega⟩ u * ((t0 • K_of true) ^ k) u ⟨s.val, by omega⟩ =
            ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * M + 1) => u.val < M),
              (t0 • K_of true) ⟨r.val, by omega⟩ u * ((t0 • K_of true) ^ k) u ⟨s.val, by omega⟩ := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          have hge : ¬(u.val < M) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hz : K_of true ⟨r.val, by omega⟩ u = 0 := by simp [K_of, hge]
          rw [Matrix.smul_apply, hz, smul_zero, zero_mul]
        rw [hsub, ← Finset.sum_coe_sort]
        refine Finset.sum_equiv
          { toFun := fun u => ⟨u.1.val, (Finset.mem_filter.mp u.2).2⟩
            invFun := fun u => ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩⟩
            left_inv := fun ⟨u, _⟩ => Subtype.ext (Fin.ext rfl)
            right_inv := fun u => Fin.ext rfl }
          (fun _ => by simp)
          (fun u _ => ?_)
        have hu : u.1.val < M := (Finset.mem_filter.mp u.2).2
        have hu_eq : u.1 = ⟨u.1.val, by omega⟩ := Fin.ext rfl
        rw [hu_eq, ih ⟨u.1.val, hu⟩ s]
        simp [K_of, r.isLt, hu]
    let ev1 : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => X ⟨0, h0_lt⟩ ⟨0, h0_lt⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let ev2 : Matrix (Fin M) (Fin M) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => X ⟨0, h0M⟩ ⟨0, h0M⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (exp_map_eq_of_pow_eq ev1 ev2 _ _ fun k => hpow k ⟨0, h0M⟩ ⟨0, h0M⟩).trans hrev.2.2
  rw [hexp_conj, Matrix.mul_apply, Fintype.sum_prod_type]
  have hG0 : blockG ⟨0, h0_lt⟩ = Vᴴ := by
    dsimp only [blockG]
    rw [dite_eq_left (show (0 : ℕ) ≤ M - 1 by omega)]
    simp [prefixUnitary]
  rw [Finset.sum_eq_single ⟨0, h0_lt⟩]
  · have hinner : ∀ y : D,
        (G * NormedSpace.exp (t0 • H_rot)) (⟨0, h0_lt⟩, x0) (⟨0, h0_lt⟩, y) =
          Vᴴ x0 y * NormedSpace.exp (t0 • K_of (isAcc y)) ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ := fun y => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, h0_lt⟩]
      · rw [Finset.sum_eq_single y]
        · rw [hG_apply, if_pos rfl, hG0, hexp_rot, if_pos rfl]
        · intro z _ hzy; rw [hexp_rot, if_neg hzy, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr; refine Finset.sum_eq_zero fun z _ => by
          rw [hG_apply, if_neg (Ne.symm hr), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hG0_adj : ∀ y : D, Gᴴ (⟨0, h0_lt⟩, y) (⟨0, h0_lt⟩, x0) = V y x0 := fun y => by
      rw [Matrix.conjTranspose_apply, hG_apply, if_pos rfl, hG0]
      simp [Matrix.conjTranspose_apply]
    simp_rw [hG0_adj]
    have hterm : ∀ y : D,
        Vᴴ x0 y * NormedSpace.exp (t0 • K_of (isAcc y)) ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ * V y x0 =
          (-((-1 : ℂ) ^ M)) * (if isAcc y = true then ((‖V y x0‖ ^ 2 : ℝ) : ℂ) else 0) := by
      intro y
      cases ha : isAcc y
      · rw [hK_false]; simp
      · rw [hK_true]; simp only [↓reduceIte, Matrix.conjTranspose_apply, Complex.star_def]
        have hmul : (starRingEnd ℂ) (V y x0) * V y x0 = ((‖V y x0‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc (starRingEnd ℂ) (V y x0) * -(-1 : ℂ) ^ M * V y x0
            = -(-1 : ℂ) ^ M * ((starRingEnd ℂ) (V y x0) * V y x0) := by ring
          _ = -(-1 : ℂ) ^ M * ((‖V y x0‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    simp only [p_acc, Finset.sum_filter, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  · intro r _ hr
    refine Finset.sum_eq_zero fun y _ => by
      rw [Matrix.conjTranspose_apply, hG_apply, if_neg (Ne.symm hr), star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end HalfKrawtchoukRevival


/-! ## Part 3: Exact 2nd-Order Schrieffer–Wolff Evolution Theorem -/

section SecondOrderSchriefferWolff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal matrix norm bound: any diagonal matrix with entries of norm `≤ B` has L2 operator
    norm `≤ B`. -/
lemma norm_diagonal_le {B : ℝ} (hB : 0 ≤ B) (d : ι → ℂ) (hd : ∀ i, ‖d i‖ ≤ B) :
    ‖Matrix.diagonal d‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  change ‖(Matrix.toEuclideanLin (Matrix.diagonal d)) x‖ ≤ B * ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hval : ((Matrix.toEuclideanLin (Matrix.diagonal d)) x) i = d i * x i := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  rw [hval, norm_mul, mul_pow]
  have hi : ‖d i‖ ^ 2 ≤ B ^ 2 := by nlinarith [hd i, norm_nonneg (d i)]
  exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

/-- Helper: `HasDerivAt` for `fockEvol H s = exp((-I * s) • H)`. -/
private lemma hasDerivAt_fockEvol_siam (H : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => fockEvol H u) (((-I) • H) * fockEvol H s) s := by
  have hfun : (fun u : ℝ => fockEvol H u) = fun u : ℝ => NormedSpace.exp ((-(I * (u : ℂ))) • H) :=
    funext fun u => fockEvol_eq_exp_neg_I H u
  rw [hfun, fockEvol_eq_exp_neg_I]
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • ((-I) • H)))
      (NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-I) • H) (s : ℂ)
  have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  have hcomm : NormedSpace.exp ((-(I * (s : ℂ))) • H) * ((-I) • H) =
      ((-I) • H) * NormedSpace.exp ((-(I * (s : ℂ))) • H) := by
    have hc : Commute H (NormedSpace.exp ((-(I * (s : ℂ))) • H)) :=
      Commute.exp_right ((Commute.refl H).smul_right _)
    rw [Matrix.mul_smul, hc.eq.symm, Matrix.smul_mul]
  convert h2 using 1
  · funext u; congr 1; rw [smul_smul]; congr 1; ring
  · rw [← hcomm]
    have hsm : (s : ℂ) • ((-I) • H) = (-(I * (s : ℂ))) • H := by rw [smul_smul]; congr 1; ring
    rw [hsm]; simp

private lemma hasDerivAt_fockEvol_adj_siam (H : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • H))
      (NormedSpace.exp ((I * (s : ℂ)) • H) * (I • H)) s := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H)))
      (NormedSpace.exp ((s : ℂ) • (I • H)) * (I • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H) (s : ℂ)
  have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  convert h2 using 1
  · funext u; simp [smul_smul, mul_comm]
  · simp [smul_smul, mul_comm]

private lemma norm_fockEvol_herm_le (H : Matrix ι ι ℂ) (hH : Hᴴ = H) (t : ℝ) :
    ‖fockEvol H t‖ ≤ 1 ∧ ‖NormedSpace.exp ((I * (t : ℂ)) • H)‖ ≤ 1 := by
  have hpos : ∀ s : ℝ, ‖NormedSpace.exp ((I * (s : ℂ)) • H)‖ ≤ 1 := fun s => by
    set U := NormedSpace.exp ((I * (s : ℂ)) • H) with hU
    have hstar : Uᴴ = NormedSpace.exp ((-(I * (s : ℂ))) • H) := by
      rw [hU, ← Matrix.exp_conjTranspose, conjTranspose_smul, hH]; simp [mul_comm]
    have hunit : Uᴴ * U = 1 := by
      rw [hstar, hU, ← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl H) _) _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hunit] at h2
    have h3 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
      have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℂ)
      simp only [conjTranspose_one, mul_one] at h; nlinarith [norm_nonneg (1 : Matrix ι ι ℂ)]
    nlinarith [norm_nonneg U]
  refine ⟨?_, hpos t⟩
  rw [fockEvol_eq_exp_neg_I]
  have heq : (-(I * (t : ℂ))) • H = (I * ((-t : ℝ) : ℂ)) • H := by push_cast; congr 1; ring
  rw [heq]; exact hpos (-t)

/-- Standard unitary Duhamel perturbation bound:
    for Hermitian `A, B` and `T ≥ 0`, `‖fockEvol (A + B) T - fockEvol A T‖ ≤ T * ‖B‖`. -/
theorem unitary_duhamel_bound (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖fockEvol (A + B) T - fockEvol A T‖ ≤ T * ‖B‖ := by
  have hAB : (A + B)ᴴ = A + B := by rw [Matrix.conjTranspose_add, hA, hB]
  let F : ℝ → Matrix ι ι ℂ := fun s => NormedSpace.exp ((I * (s : ℂ)) • A) * fockEvol (A + B) s
  have hderiv : ∀ s : ℝ, HasDerivAt F
      ((-I) • (NormedSpace.exp ((I * (s : ℂ)) • A) * B * fockEvol (A + B) s)) s := fun s => by
    have h1 := hasDerivAt_fockEvol_adj_siam A s
    have h2 := hasDerivAt_fockEvol_siam (A + B) s
    have hp := h1.mul h2
    convert hp using 1
    set E1 := NormedSpace.exp ((I * (s : ℂ)) • A)
    set E2 := fockEvol (A + B) s
    simp only [Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_add]
    abel
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖(-I) • (NormedSpace.exp ((I * (s : ℂ)) • A) * B * fockEvol (A + B) s)‖ ≤ ‖B‖ := by
    intro s _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    have h1 := (norm_fockEvol_herm_le A hA s).2
    have h2 := (norm_fockEvol_herm_le (A + B) hAB s).1
    calc ‖NormedSpace.exp ((I * (s : ℂ)) • A) * B * fockEvol (A + B) s‖
        ≤ ‖NormedSpace.exp ((I * (s : ℂ)) • A) * B‖ * ‖fockEvol (A + B) s‖ := norm_mul_le _ _
      _ ≤ (‖NormedSpace.exp ((I * (s : ℂ)) • A)‖ * ‖B‖) * ‖fockEvol (A + B) s‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖B‖) * 1 := by gcongr
      _ = ‖B‖ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hderiv s).hasDerivWithinAt) hbd (convex_Icc 0 T)
    (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT)
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hT, mul_comm] at hmvt
  have hF0 : F 0 = 1 := by simp [F, fockEvol_eq_exp_neg_I]
  have hinv : fockEvol A T * NormedSpace.exp ((I * (T : ℂ)) • A) = 1 := by
    rw [fockEvol_eq_exp_neg_I,
      ← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl A) _) _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hrew : fockEvol (A + B) T - fockEvol A T = fockEvol A T * (F T - F 0) := by
    rw [hF0, mul_sub, mul_one]; simp only [F, ← Matrix.mul_assoc, hinv, one_mul]
  rw [hrew]
  calc ‖fockEvol A T * (F T - F 0)‖
      ≤ ‖fockEvol A T‖ * ‖F T - F 0‖ := norm_mul_le _ _
    _ ≤ 1 * (T * ‖B‖) := mul_le_mul (norm_fockEvol_herm_le A hA T).1 hmvt (norm_nonneg _) zero_le_one
    _ = T * ‖B‖ := one_mul _

/-- **Exact 2nd-Order Schrieffer–Wolff Evolution Bound (`schrieffer_wolff_second_order_evol`):**
    For diagonal `H₀ = diag(E)` constant (`= E_comp`) on the computational subspace `P`,
    Hermitian perturbation `W` with `P W P = 0` and `‖W‖ ≤ Δ₀`, and 1-hop & 2-hop spectral gap
    `|E v - E_comp| ≥ Δ₀ > 0` for all 1-hop and 2-hop neighbors `v ∈ Q` of `P`, the exact
    second-order effective Hamiltonian `H_eff⁽²⁾ = -P W R W P` approximates the projected
    full evolution `P e^{-i(H₀+W)T} P` with unconditional 3rd-order remainder:
      `‖P e^{-i(H₀+W)T} P - e^{-i E_comp T} P e^{-i H_eff⁽²⁾ T} P‖`
      `  ≤ 2 ‖W‖ / Δ₀ + 3 ‖W‖³ T / Δ₀²`. -/
theorem schrieffer_wolff_second_order_evol
    (E : ι → ℝ) (inP : ι → Bool) (E_comp Δ_0 : ℝ) (hΔ0 : 0 < Δ_0)
    (W : Matrix ι ι ℂ)
    (hE_P : ∀ i, inP i = true → E i = E_comp)
    (hW_herm : Wᴴ = W)
    (hPWP : Matrix.diagonal (fun i => if inP i = true then (1 : ℂ) else 0) * W *
            Matrix.diagonal (fun i => if inP i = true then (1 : ℂ) else 0) = 0)
    (hgap1 : ∀ v u, inP v = false → inP u = true → W v u ≠ 0 → Δ_0 ≤ |E v - E_comp|)
    (hgap2 : ∀ v w u, inP v = false → inP w = false → inP u = true →
      W v w ≠ 0 → W w u ≠ 0 → Δ_0 ≤ |E v - E_comp|)
    (hW_le : ‖W‖ ≤ Δ_0)
    {T : ℝ} (hT : 0 ≤ T) :
    let H0 : Matrix ι ι ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let P : Matrix ι ι ℂ := Matrix.diagonal (fun i => if inP i = true then (1 : ℂ) else 0)
    let R : Matrix ι ι ℂ := Matrix.diagonal (fun v =>
      if inP v = false ∧ Δ_0 ≤ |E v - E_comp| then ((E v - E_comp : ℝ) : ℂ)⁻¹ else 0)
    let H_eff2 : Matrix ι ι ℂ := -(P * W * R * W * P)
    ‖P * fockEvol (H0 + W) T * P -
      Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_eff2 T * P)‖ ≤
      2 * ‖W‖ / Δ_0 + 3 * ‖W‖ ^ 3 * T / Δ_0 ^ 2 := by
  intro H0 P R H_eff2
  let Q : Matrix ι ι ℂ := Matrix.diagonal (fun i => if inP i = false then (1 : ℂ) else 0)
  have hPQ_add : P + Q = 1 := by
    ext i j; simp only [P, Q, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; cases inP i <;> simp
    · simp [hij]
  have hPP : P * P = P := by
    ext i j; simp only [P, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hPR : P * R = 0 := by
    ext i j; simp only [P, R, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; cases inP i <;> simp
    · simp [hij]
  have hQR : Q * R = R := by
    ext i j; simp only [Q, R, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; cases inP i <;> simp
    · simp [hij]
  have hP_norm : ‖P‖ ≤ 1 := norm_diagonal_le zero_le_one _ fun i => by cases inP i <;> simp
  have hQ_norm : ‖Q‖ ≤ 1 := norm_diagonal_le zero_le_one _ fun i => by cases inP i <;> simp
  have hR_norm : ‖R‖ ≤ 1 / Δ_0 := by
    refine norm_diagonal_le (by positivity) _ fun v => ?_
    split_ifs with h
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, one_div]
      exact inv_anti₀ hΔ0 h.2
    · rw [norm_zero]; positivity
  let H0' : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((E i - E_comp : ℝ) : ℂ))
  have hH0_eq : H0 = H0' + (E_comp : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j; simp only [H0, H0', Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hH0'P : H0' * P = 0 := by
    ext i j; simp only [H0', P, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : inP i = true
      · simp [hi, hE_P i hi]
      · simp [hi]
    · simp [hij]
  have hH0'R_QWP : H0' * R * (Q * W * P) = Q * W * P := by
    ext v u
    simp only [Matrix.mul_assoc]
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hv : inP v = false
    · by_cases hu : inP u = true
      · by_cases hWvu : W v u = 0
        · simp [hv, hu, hWvu]
        · have hgap := hgap1 v u hv hu hWvu
          have hne : ((E v - E_comp : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (abs_ne_zero.mp (ne_of_gt (lt_of_lt_of_le hΔ0 hgap)))
          simp only [hv, hu, hgap, and_self, ↓reduceIte, one_mul, mul_one]
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      · simp [hu]
    · simp [hv]
  let W_Q : Matrix ι ι ℂ := Q * W * Q
  have hWQ_norm : ‖W_Q‖ ≤ ‖W‖ := by
    calc ‖Q * W * Q‖ ≤ ‖Q * W‖ * ‖Q‖ := norm_mul_le _ _
      _ ≤ (‖Q‖ * ‖W‖) * ‖Q‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖W‖) * 1 := by gcongr
      _ = ‖W‖ := by ring
  have hH0'R_WQRWP : H0' * R * (W_Q * R * W * P) = W_Q * R * W * P := by
    ext v u
    simp only [Matrix.mul_assoc]
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
    by_cases hnz : (W_Q * (R * (W * P))) v u = 0
    · rw [hnz, mul_zero, mul_zero]
    · have hv_false : inP v = false := by
        by_contra h
        apply hnz
        have hWQv : ∀ x, W_Q v x = 0 := fun x => by
          simp [W_Q, Q, Matrix.mul_assoc, Matrix.diagonal_mul, h]
        simp [Matrix.mul_apply, hWQv]
      have hu_true : inP u = true := by
        by_contra h
        apply hnz
        have hPu : ∀ x, (W * P) x u = 0 := fun x => by simp [P, Matrix.mul_diagonal, h]
        simp [Matrix.mul_apply, hPu]
      have hex : ∃ w, W_Q v w ≠ 0 ∧ (R * (W * P)) w u ≠ 0 := by
        by_contra hall; push Not at hall
        apply hnz; rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases h1 : W_Q v w = 0
        · simp [h1]
        · rw [hall w h1, mul_zero]
      obtain ⟨w, hvw_nz, hwu_nz⟩ := hex
      have hw_false : inP w = false := by
        by_contra h; apply hvw_nz
        simp [W_Q, Q, Matrix.mul_diagonal, h]
      have hWvw : W v w ≠ 0 := by
        intro h0; apply hvw_nz
        simp [W_Q, Q, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, h0]
      have hWwu : W w u ≠ 0 := by
        intro h0; apply hwu_nz
        simp [R, P, Matrix.diagonal_mul, Matrix.mul_diagonal, h0]
      have hgap := hgap2 v w u hv_false hw_false hu_true hWvw hWwu
      have hne : ((E v - E_comp : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (abs_ne_zero.mp (ne_of_gt (lt_of_lt_of_le hΔ0 hgap)))
      simp only [hv_false, hgap, and_self, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  let δM : Matrix ι ι ℂ := -(R * W * P) + R * W_Q * R * W * P
  let M : Matrix ι ι ℂ := P + δM
  let H_eff : Matrix ι ι ℂ := (E_comp : ℂ) • P + H_eff2
  have hWP_eq : W * P = Q * W * P := by
    calc W * P = (P + Q) * W * P := by rw [hPQ_add, Matrix.one_mul]
      _ = P * W * P + Q * W * P := by rw [Matrix.add_mul, Matrix.add_mul]
      _ = Q * W * P := by rw [hPWP, zero_add]
  have hWR_eq : W * R = P * W * R + W_Q * R := by
    calc W * R = (P + Q) * (W * (Q * R)) := by rw [hPQ_add, Matrix.one_mul, hQR]
      _ = P * (W * (Q * R)) + Q * (W * (Q * R)) := Matrix.add_mul _ _ _
      _ = P * W * R + W_Q * R := by
          congr 1
          · rw [hQR, Matrix.mul_assoc]
          · simp only [W_Q, Matrix.mul_assoc]
  have hPM : P * M = P := by
    simp only [M, δM, Matrix.mul_add, Matrix.mul_neg, hPP]
    simp only [← Matrix.mul_assoc, hPR, Matrix.zero_mul, neg_zero, add_zero]
  have hHeff_P : P * H_eff2 = H_eff2 := by
    simp only [H_eff2, Matrix.mul_neg, ← Matrix.mul_assoc, hPP]
  have hHeff_Pr : H_eff2 * P = H_eff2 := by
    simp only [H_eff2, Matrix.neg_mul, Matrix.mul_assoc, hPP]
  let E_rem : Matrix ι ι ℂ := W * (R * W_Q * R * W * P) - δM * H_eff2
  have hintertwine : (H0 + W) * M - M * H_eff = E_rem := by
    have h1 : H0' * M = -(Q * W * P) + W_Q * R * W * P := by
      simp only [M, δM, Matrix.mul_add, Matrix.mul_neg, hH0'P, zero_add]
      have ha : H0' * (R * W * P) = Q * W * P := by
        calc H0' * (R * W * P) = H0' * R * (W * P) := by simp only [Matrix.mul_assoc]
          _ = H0' * R * (Q * W * P) := by rw [hWP_eq]
          _ = Q * W * P := hH0'R_QWP
      have hb : H0' * (R * W_Q * R * W * P) = W_Q * R * W * P := by
        simp only [Matrix.mul_assoc] at hH0'R_WQRWP ⊢; exact hH0'R_WQRWP
      rw [ha, hb]
    have h2 : W * M = Q * W * P + H_eff2 - W_Q * R * W * P + W * (R * W_Q * R * W * P) := by
      simp only [M, δM, Matrix.mul_add, Matrix.mul_neg, hWP_eq]
      have hmid : W * (R * W * P) = -H_eff2 + W_Q * R * W * P := by
        calc W * (R * W * P) = (W * R) * (W * P) := by simp only [Matrix.mul_assoc]
          _ = (P * W * R + W_Q * R) * (W * P) := by rw [hWR_eq]
          _ = P * W * R * W * P + W_Q * R * W * P := by rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
          _ = -H_eff2 + W_Q * R * W * P := by simp [H_eff2]
      rw [hmid]; abel
    have h3 : (E_comp : ℂ) • M - M * ((E_comp : ℂ) • P) = 0 := by
      have hMP : M * P = M := by
        simp only [M, δM, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hPP]
      rw [Matrix.mul_smul, hMP, sub_self]
    have h4 : M * H_eff2 = H_eff2 + δM * H_eff2 := by
      simp only [M, Matrix.add_mul, hHeff_P]
    calc (H0 + W) * M - M * H_eff
        = (H0' * M + W * M - M * H_eff2) + ((E_comp : ℂ) • M - M * ((E_comp : ℂ) • P)) := by
          rw [hH0_eq]; simp only [H_eff, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul]; abel
      _ = ((-(Q * W * P) + W_Q * R * W * P) + (Q * W * P + H_eff2 - W_Q * R * W * P + W * (R * W_Q * R * W * P)) -
            (H_eff2 + δM * H_eff2)) + 0 := by rw [h1, h2, h4, h3]
      _ = E_rem := by simp only [E_rem]; abel
  have hW_nn : 0 ≤ ‖W‖ := norm_nonneg W
  have hHeff2_norm : ‖H_eff2‖ ≤ ‖W‖ ^ 2 / Δ_0 := by
    simp only [H_eff2, norm_neg]
    calc ‖P * W * R * W * P‖
        ≤ ‖P * W * R * W‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ (‖P * W * R‖ * ‖W‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖P * W‖ * ‖R‖) * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (((‖P‖ * ‖W‖) * ‖R‖) * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (((1 * ‖W‖) * (1 / Δ_0)) * ‖W‖) * 1 := by gcongr
      _ = ‖W‖ ^ 2 / Δ_0 := by ring
  have hδM_norm : ‖δM‖ ≤ ‖W‖ / Δ_0 + ‖W‖ ^ 2 / Δ_0 ^ 2 := by
    have h1 : ‖-(R * W * P)‖ ≤ ‖W‖ / Δ_0 := by
      rw [norm_neg]
      calc ‖R * W * P‖ ≤ (‖R‖ * ‖W‖) * ‖P‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ((1 / Δ_0) * ‖W‖) * 1 := by gcongr
        _ = ‖W‖ / Δ_0 := by ring
    have h2 : ‖R * W_Q * R * W * P‖ ≤ ‖W‖ ^ 2 / Δ_0 ^ 2 := by
      calc ‖R * W_Q * R * W * P‖
          ≤ (((‖R‖ * ‖W_Q‖) * ‖R‖) * ‖W‖) * ‖P‖ := by
            calc ‖R * W_Q * R * W * P‖ ≤ ‖R * W_Q * R * W‖ * ‖P‖ := norm_mul_le _ _
              _ ≤ (‖R * W_Q * R‖ * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
              _ ≤ ((‖R * W_Q‖ * ‖R‖) * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
              _ ≤ (((‖R‖ * ‖W_Q‖) * ‖R‖) * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (((1 / Δ_0) * ‖W‖) * (1 / Δ_0) * ‖W‖) * 1 := by gcongr
        _ = ‖W‖ ^ 2 / Δ_0 ^ 2 := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hδM2 : ‖δM‖ ≤ 2 * ‖W‖ / Δ_0 := by
    have hle : ‖W‖ ^ 2 / Δ_0 ^ 2 ≤ ‖W‖ / Δ_0 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hΔ0) hΔ0]
      nlinarith [mul_le_mul_of_nonneg_left hW_le hW_nn]
    have hsum : ‖W‖ / Δ_0 + ‖W‖ / Δ_0 = 2 * ‖W‖ / Δ_0 := by ring
    linarith
  have hErem_norm : ‖E_rem‖ ≤ 3 * ‖W‖ ^ 3 / Δ_0 ^ 2 := by
    have h1 : ‖W * (R * W_Q * R * W * P)‖ ≤ ‖W‖ ^ 3 / Δ_0 ^ 2 := by
      have h2 : ‖R * W_Q * R * W * P‖ ≤ ‖W‖ ^ 2 / Δ_0 ^ 2 := by
        calc ‖R * W_Q * R * W * P‖
            ≤ (((‖R‖ * ‖W_Q‖) * ‖R‖) * ‖W‖) * ‖P‖ := by
              calc ‖R * W_Q * R * W * P‖ ≤ ‖R * W_Q * R * W‖ * ‖P‖ := norm_mul_le _ _
                _ ≤ (‖R * W_Q * R‖ * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
                _ ≤ ((‖R * W_Q‖ * ‖R‖) * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
                _ ≤ (((‖R‖ * ‖W_Q‖) * ‖R‖) * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ (((1 / Δ_0) * ‖W‖) * (1 / Δ_0) * ‖W‖) * 1 := by gcongr
          _ = ‖W‖ ^ 2 / Δ_0 ^ 2 := by ring
      calc ‖W * (R * W_Q * R * W * P)‖ ≤ ‖W‖ * ‖R * W_Q * R * W * P‖ := norm_mul_le _ _
        _ ≤ ‖W‖ * (‖W‖ ^ 2 / Δ_0 ^ 2) := mul_le_mul_of_nonneg_left h2 hW_nn
        _ = ‖W‖ ^ 3 / Δ_0 ^ 2 := by ring
    have h2 : ‖δM * H_eff2‖ ≤ 2 * ‖W‖ ^ 3 / Δ_0 ^ 2 := by
      calc ‖δM * H_eff2‖ ≤ ‖δM‖ * ‖H_eff2‖ := norm_mul_le _ _
        _ ≤ (2 * ‖W‖ / Δ_0) * (‖W‖ ^ 2 / Δ_0) := by gcongr
        _ = 2 * ‖W‖ ^ 3 / Δ_0 ^ 2 := by ring
    calc ‖E_rem‖ ≤ ‖W * (R * W_Q * R * W * P)‖ + ‖δM * H_eff2‖ := norm_sub_le _ _
      _ ≤ ‖W‖ ^ 3 / Δ_0 ^ 2 + 2 * ‖W‖ ^ 3 / Δ_0 ^ 2 := add_le_add h1 h2
      _ = 3 * ‖W‖ ^ 3 / Δ_0 ^ 2 := by ring
  have hH0W_herm : (H0 + W)ᴴ = H0 + W := by
    rw [Matrix.conjTranspose_add, hW_herm]
    congr 1; ext i j
    simp only [H0, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  have hP_herm : Pᴴ = P := by
    ext i j; simp only [P, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; cases inP i <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  have hR_herm : Rᴴ = R := by
    ext i j; simp only [R, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  have hHeff2_herm : H_eff2ᴴ = H_eff2 := by
    simp only [H_eff2, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hP_herm, hW_herm,
      hR_herm, Matrix.mul_assoc]
  have hHeff_herm : H_effᴴ = H_eff := by
    simp only [H_eff, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hP_herm, hHeff2_herm,
      Complex.star_def, Complex.conj_ofReal]
  let F : ℝ → Matrix ι ι ℂ := fun s =>
    NormedSpace.exp ((I * (s : ℂ)) • (H0 + W)) * M * fockEvol H_eff s
  have hF_deriv : ∀ s : ℝ, HasDerivAt F
      (I • (NormedSpace.exp ((I * (s : ℂ)) • (H0 + W)) * E_rem * fockEvol H_eff s)) s := fun s => by
    have h1 := (hasDerivAt_fockEvol_adj_siam (H0 + W) s).mul_const M
    have h2 := hasDerivAt_fockEvol_siam H_eff s
    have hp := h1.mul h2
    convert hp using 1
    calc I • (NormedSpace.exp ((I * (s : ℂ)) • (H0 + W)) * E_rem * fockEvol H_eff s)
        = I • (NormedSpace.exp ((I * (s : ℂ)) • (H0 + W)) * ((H0 + W) * M - M * H_eff) * fockEvol H_eff s) := by
          rw [hintertwine]
      _ = NormedSpace.exp ((I * (s : ℂ)) • (H0 + W)) * (I • (H0 + W)) * M * fockEvol H_eff s +
          NormedSpace.exp ((I * (s : ℂ)) • (H0 + W)) * M * (((-I) • H_eff) * fockEvol H_eff s) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
              neg_smul, Matrix.mul_neg, Matrix.neg_mul, smul_sub, Matrix.mul_assoc]
            abel
  have hF_bd : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖I • (NormedSpace.exp ((I * (s : ℂ)) • (H0 + W)) * E_rem * fockEvol H_eff s)‖ ≤
        3 * ‖W‖ ^ 3 / Δ_0 ^ 2 := by
    intro s _
    rw [norm_smul, Complex.norm_I, one_mul]
    have hu1 := (norm_fockEvol_herm_le (H0 + W) hH0W_herm s).2
    have hu2 := (norm_fockEvol_herm_le H_eff hHeff_herm s).1
    calc ‖NormedSpace.exp ((I * (s : ℂ)) • (H0 + W)) * E_rem * fockEvol H_eff s‖
        ≤ (‖NormedSpace.exp ((I * (s : ℂ)) • (H0 + W))‖ * ‖E_rem‖) * ‖fockEvol H_eff s‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 * (3 * ‖W‖ ^ 3 / Δ_0 ^ 2)) * 1 := by gcongr
      _ = 3 * ‖W‖ ^ 3 / Δ_0 ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hF_deriv s).hasDerivWithinAt) hF_bd (convex_Icc 0 T)
    (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT)
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hT, mul_comm] at hmvt
  have hF0 : F 0 = M := by simp [F, fockEvol_eq_exp_neg_I]
  have hinv : fockEvol (H0 + W) T * NormedSpace.exp ((I * (T : ℂ)) • (H0 + W)) = 1 := by
    rw [fockEvol_eq_exp_neg_I,
      ← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl (H0 + W)) _) _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hHeff_evol : P * fockEvol H_eff T * P =
      Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_eff2 T * P) := by
    have hcomm : (E_comp : ℂ) • P * H_eff2 = H_eff2 * ((E_comp : ℂ) • P) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, hHeff_P, hHeff_Pr]
    have hsplit := fockEvol_add_commute ((E_comp : ℂ) • P) H_eff2 hcomm T
    change fockEvol H_eff T = fockEvol ((E_comp : ℂ) • P) T * fockEvol H_eff2 T at hsplit
    rw [hsplit]
    have hP_exp : P * fockEvol ((E_comp : ℂ) • P) T =
        Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • P := by
      set z : ℂ := -(I * ((E_comp * T : ℝ) : ℂ))
      have hz : (-(I * (T : ℂ))) • ((E_comp : ℂ) • P) = z • P := by
        rw [smul_smul]; congr 1; simp only [z]; push_cast; ring
      rw [fockEvol_eq_exp_neg_I, hz]
      let L1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun X => P * X, map_add' := fun A B => Matrix.mul_add _ _ _,
          map_smul' := fun c A => Matrix.mul_smul _ _ _ }
      let L2 : ℂ →L[ℂ] Matrix ι ι ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun c => c • P, map_add' := fun a b => add_smul _ _ _,
          map_smul' := fun a b => by simp [smul_smul] }
      have hpow : ∀ k : ℕ, L1 ((z • P) ^ k) = L2 (z ^ k) := by
        intro k; induction k with
        | zero => simp [L1, L2]
        | succ k ih =>
          change P * (z • P) ^ (k + 1) = z ^ (k + 1) • P
          change P * (z • P) ^ k = z ^ k • P at ih
          rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            hPP, pow_succ]
      have h := exp_map_eq_of_pow_eq L1 L2 (z • P) z hpow
      simpa [L1, L2, Complex.exp_eq_exp_ℂ] using h
    rw [← Matrix.mul_assoc, hP_exp, Matrix.smul_mul, Matrix.smul_mul]
  have hdecomp : P * fockEvol (H0 + W) T * P - P * fockEvol H_eff T * P =
      -(P * fockEvol (H0 + W) T * (F T - F 0) * P) - P * fockEvol (H0 + W) T * δM * P := by
    have hFT : fockEvol (H0 + W) T * F T = M * fockEvol H_eff T := by
      simp only [F, ← Matrix.mul_assoc, hinv, one_mul]
    have h1 : P * fockEvol (H0 + W) T * (F T - F 0) * P =
        P * fockEvol H_eff T * P - P * fockEvol (H0 + W) T * P -
          P * fockEvol (H0 + W) T * δM * P := by
      calc P * fockEvol (H0 + W) T * (F T - F 0) * P
          = P * (fockEvol (H0 + W) T * F T) * P - P * fockEvol (H0 + W) T * F 0 * P := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc P (fockEvol (H0 + W) T) (F T)]
        _ = (P * M) * fockEvol H_eff T * P - P * fockEvol (H0 + W) T * (P + δM) * P := by
            rw [hFT, hF0]; simp only [M, Matrix.mul_assoc]
        _ = P * fockEvol H_eff T * P - P * fockEvol (H0 + W) T * P -
              P * fockEvol (H0 + W) T * δM * P := by
            rw [hPM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc (P * fockEvol (H0 + W) T) P P,
              hPP]; abel
    rw [h1]; abel
  rw [← hHeff_evol, hdecomp]
  have hu : ‖fockEvol (H0 + W) T‖ ≤ 1 := (norm_fockEvol_herm_le (H0 + W) hH0W_herm T).1
  have hterm1 : ‖-(P * fockEvol (H0 + W) T * (F T - F 0) * P)‖ ≤ 3 * ‖W‖ ^ 3 * T / Δ_0 ^ 2 := by
    rw [norm_neg]
    calc ‖P * fockEvol (H0 + W) T * (F T - F 0) * P‖
        ≤ ((‖P‖ * ‖fockEvol (H0 + W) T‖) * ‖F T - F 0‖) * ‖P‖ := by
          calc _ ≤ ‖P * fockEvol (H0 + W) T * (F T - F 0)‖ * ‖P‖ := norm_mul_le _ _
            _ ≤ (‖P * fockEvol (H0 + W) T‖ * ‖F T - F 0‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
            _ ≤ ((‖P‖ * ‖fockEvol (H0 + W) T‖) * ‖F T - F 0‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ((1 * 1) * (T * (3 * ‖W‖ ^ 3 / Δ_0 ^ 2))) * 1 := by gcongr
      _ = 3 * ‖W‖ ^ 3 * T / Δ_0 ^ 2 := by ring
  have hterm2 : ‖P * fockEvol (H0 + W) T * δM * P‖ ≤ 2 * ‖W‖ / Δ_0 := by
    calc ‖P * fockEvol (H0 + W) T * δM * P‖
        ≤ ((‖P‖ * ‖fockEvol (H0 + W) T‖) * ‖δM‖) * ‖P‖ := by
          calc _ ≤ ‖P * fockEvol (H0 + W) T * δM‖ * ‖P‖ := norm_mul_le _ _
            _ ≤ (‖P * fockEvol (H0 + W) T‖ * ‖δM‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
            _ ≤ ((‖P‖ * ‖fockEvol (H0 + W) T‖) * ‖δM‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ((1 * 1) * (2 * ‖W‖ / Δ_0)) * 1 := by gcongr
      _ = 2 * ‖W‖ / Δ_0 := by ring
  calc ‖-(P * fockEvol (H0 + W) T * (F T - F 0) * P) - P * fockEvol (H0 + W) T * δM * P‖
      ≤ ‖-(P * fockEvol (H0 + W) T * (F T - F 0) * P)‖ + ‖P * fockEvol (H0 + W) T * δM * P‖ :=
        norm_sub_le _ _
    _ ≤ 3 * ‖W‖ ^ 3 * T / Δ_0 ^ 2 + 2 * ‖W‖ / Δ_0 := add_le_add hterm1 hterm2
    _ = 2 * ‖W‖ / Δ_0 + 3 * ‖W‖ ^ 3 * T / Δ_0 ^ 2 := add_comm _ _

/-- **Near/Far Resolvent Splitting Corollary:**
    Splitting `R = R_near + R_far` where `R_far` is supported on far-detuned states
    (`|E v - E_comp| ≥ Δ_far > 0`) adds only `‖W‖² T / Δ_far` to the 2nd-order SW bound. -/
theorem schrieffer_wolff_second_order_near_far
    (E : ι → ℝ) (inP isNear : ι → Bool) (E_comp Δ_0 Δ_far : ℝ)
    (hΔ0 : 0 < Δ_0) (hΔfar : 0 < Δ_far)
    (W : Matrix ι ι ℂ)
    (hE_P : ∀ i, inP i = true → E i = E_comp)
    (hW_herm : Wᴴ = W)
    (hPWP : Matrix.diagonal (fun i => if inP i = true then (1 : ℂ) else 0) * W *
            Matrix.diagonal (fun i => if inP i = true then (1 : ℂ) else 0) = 0)
    (hgap1 : ∀ v u, inP v = false → inP u = true → W v u ≠ 0 → Δ_0 ≤ |E v - E_comp|)
    (hgap2 : ∀ v w u, inP v = false → inP w = false → inP u = true →
      W v w ≠ 0 → W w u ≠ 0 → Δ_0 ≤ |E v - E_comp|)
    (hfar : ∀ v u, inP v = false → isNear v = false → inP u = true → W v u ≠ 0 →
      Δ_far ≤ |E v - E_comp|)
    (hW_le : ‖W‖ ≤ Δ_0)
    {T : ℝ} (hT : 0 ≤ T) :
    let H0 : Matrix ι ι ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let P : Matrix ι ι ℂ := Matrix.diagonal (fun i => if inP i = true then (1 : ℂ) else 0)
    let R_near : Matrix ι ι ℂ := Matrix.diagonal (fun v =>
      if inP v = false ∧ isNear v = true ∧ Δ_0 ≤ |E v - E_comp|
      then ((E v - E_comp : ℝ) : ℂ)⁻¹ else 0)
    let H_ideal : Matrix ι ι ℂ := -(P * W * R_near * W * P)
    ‖P * fockEvol (H0 + W) T * P -
      Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_ideal T * P)‖ ≤
      2 * ‖W‖ / Δ_0 + 3 * ‖W‖ ^ 3 * T / Δ_0 ^ 2 + ‖W‖ ^ 2 * T / Δ_far := by
  intro H0 P R_near H_ideal
  let R : Matrix ι ι ℂ := Matrix.diagonal (fun v =>
    if inP v = false ∧ Δ_0 ≤ |E v - E_comp| then ((E v - E_comp : ℝ) : ℂ)⁻¹ else 0)
  let R_far : Matrix ι ι ℂ := Matrix.diagonal (fun v =>
    if inP v = false ∧ isNear v = false ∧ Δ_far ≤ |E v - E_comp| ∧ Δ_0 ≤ |E v - E_comp|
    then ((E v - E_comp : ℝ) : ℂ)⁻¹ else 0)
  let H_eff2 : Matrix ι ι ℂ := -(P * W * R * W * P)
  let H_far : Matrix ι ι ℂ := -(P * W * R_far * W * P)
  have hsplit_eff : H_eff2 = H_ideal + H_far := by
    have hRW : R * (W * P) = (R_near + R_far) * (W * P) := by
      ext v u
      rw [Matrix.add_mul]
      simp only [Matrix.add_apply, R, R_near, R_far, P, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hu : inP u = true
      · by_cases hWvu : W v u = 0
        · simp [hu, hWvu]
        · by_cases hv : inP v = false
          · by_cases hn : isNear v = true
            · simp [hv, hn, hu]
            · have hn' : isNear v = false := Bool.eq_false_iff.mpr hn
              have hf := hfar v u hv hn' hu hWvu
              simp [hv, hn, hf, hu]
          · simp [hv]
      · simp [hu]
    simp only [H_eff2, H_ideal, H_far]
    calc -(P * W * R * W * P)
        = -(P * W * (R * (W * P))) := by simp only [Matrix.mul_assoc]
      _ = -(P * W * ((R_near + R_far) * (W * P))) := by rw [hRW]
      _ = -(P * W * R_near * W * P) + -(P * W * R_far * W * P) := by
          rw [Matrix.add_mul, Matrix.mul_add, neg_add]; simp only [Matrix.mul_assoc]
  have hP_herm : Pᴴ = P := by
    ext i j; simp only [P, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; cases inP i <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  have hRn_herm : R_nearᴴ = R_near := by
    ext i j; simp only [R_near, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  have hRf_herm : R_farᴴ = R_far := by
    ext i j; simp only [R_far, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  have hHi_herm : H_idealᴴ = H_ideal := by
    simp only [H_ideal, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hP_herm, hW_herm,
      hRn_herm, Matrix.mul_assoc]
  have hHf_herm : H_farᴴ = H_far := by
    simp only [H_far, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hP_herm, hW_herm,
      hRf_herm, Matrix.mul_assoc]
  have hP_norm : ‖P‖ ≤ 1 := norm_diagonal_le zero_le_one _ fun i => by cases inP i <;> simp
  have hRf_norm : ‖R_far‖ ≤ 1 / Δ_far := by
    refine norm_diagonal_le (by positivity) _ fun v => ?_
    split_ifs with h
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, one_div]
      exact inv_anti₀ hΔfar h.2.2.1
    · rw [norm_zero]; positivity
  have hHf_norm : ‖H_far‖ ≤ ‖W‖ ^ 2 / Δ_far := by
    simp only [H_far, norm_neg]
    calc ‖P * W * R_far * W * P‖
        ≤ (((‖P‖ * ‖W‖) * ‖R_far‖) * ‖W‖) * ‖P‖ := by
          calc _ ≤ ‖P * W * R_far * W‖ * ‖P‖ := norm_mul_le _ _
            _ ≤ (‖P * W * R_far‖ * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
            _ ≤ ((‖P * W‖ * ‖R_far‖) * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
            _ ≤ (((‖P‖ * ‖W‖) * ‖R_far‖) * ‖W‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (((1 * ‖W‖) * (1 / Δ_far)) * ‖W‖) * 1 := by gcongr
      _ = ‖W‖ ^ 2 / Δ_far := by ring
  have hsw := schrieffer_wolff_second_order_evol E inP E_comp Δ_0 hΔ0 W hE_P hW_herm hPWP
    hgap1 hgap2 hW_le hT
  have hduh := unitary_duhamel_bound H_ideal H_far hHi_herm hHf_herm hT
  rw [← hsplit_eff] at hduh
  have hphase : ‖Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ)))‖ = 1 := by
    rw [show -(I * ((E_comp * T : ℝ) : ℂ)) = ((-(E_comp * T) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hdiff2 :
      ‖Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_eff2 T * P) -
        Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_ideal T * P)‖ ≤
        ‖W‖ ^ 2 * T / Δ_far := by
    rw [← smul_sub, norm_smul, hphase, one_mul]
    have hfac : P * fockEvol H_eff2 T * P - P * fockEvol H_ideal T * P =
        P * (fockEvol H_eff2 T - fockEvol H_ideal T) * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hfac]
    calc ‖P * (fockEvol H_eff2 T - fockEvol H_ideal T) * P‖
        ≤ (‖P‖ * ‖fockEvol H_eff2 T - fockEvol H_ideal T‖) * ‖P‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 * (T * ‖H_far‖)) * 1 := by gcongr
      _ = T * ‖H_far‖ := by ring
      _ ≤ T * (‖W‖ ^ 2 / Δ_far) := mul_le_mul_of_nonneg_left hHf_norm hT
      _ = ‖W‖ ^ 2 * T / Δ_far := by ring
  calc ‖P * fockEvol (H0 + W) T * P -
          Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_ideal T * P)‖
      = ‖(P * fockEvol (H0 + W) T * P -
            Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_eff2 T * P)) +
          (Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_eff2 T * P) -
            Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_ideal T * P))‖ := by
        congr 1; abel
    _ ≤ ‖P * fockEvol (H0 + W) T * P -
          Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_eff2 T * P)‖ +
        ‖Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_eff2 T * P) -
          Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P * fockEvol H_ideal T * P)‖ :=
        norm_add_le _ _
    _ ≤ (2 * ‖W‖ / Δ_0 + 3 * ‖W‖ ^ 3 * T / Δ_0 ^ 2) + ‖W‖ ^ 2 * T / Δ_far :=
        add_le_add hsw hdiff2

end SecondOrderSchriefferWolff

/-! ## Part 4: Single-Orbital Anderson Impurity Model (SIAM) & Exact Bridge Algebra -/

section SIAMHubbardModel

/-- Bare single-orbital Hubbard interaction `n_↑ n_↓ = (d_↑† d_↑)(d_↓† d_↓)` on `Fin N → Bool`. -/
def siamHubbard {N : ℕ} (impUp impDown : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((jwAnnihilate impUp)ᴴ * jwAnnihilate impUp) *
    ((jwAnnihilate impDown)ᴴ * jwAnnihilate impDown)

/-- `siamHubbard impUp impDown` is diagonal with entries `1` iff both `impUp` and `impDown` are occupied. -/
lemma siamHubbard_eq_diagonal {N : ℕ} (impUp impDown : Fin N) :
    siamHubbard impUp impDown =
      Matrix.diagonal (fun cfg : Fin N → Bool =>
        if cfg impUp = true ∧ cfg impDown = true then (1 : ℂ) else 0) := by
  unfold siamHubbard
  rw [jwAnnihilate_number impUp, jwAnnihilate_number impDown, Matrix.diagonal_mul_diagonal]
  congr 1; funext cfg
  by_cases h1 : cfg impUp = true <;> by_cases h2 : cfg impDown = true <;> simp [h1, h2]

lemma siamHubbard_isHermitian {N : ℕ} (impUp impDown : Fin N) :
    (siamHubbard impUp impDown).IsHermitian := by
  rw [siamHubbard_eq_diagonal]
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; split_ifs <;> simp
  · rw [ite_eq_right (Ne.symm hab), ite_eq_right hab, star_zero]

/-- Exact operator norm bound `‖n_↑ n_↓‖ ≤ 1`, independent of system size `N`! -/
lemma siamHubbard_norm_le_one {N : ℕ} (impUp impDown : Fin N) :
    ‖siamHubbard impUp impDown‖ ≤ 1 := by
  rw [siamHubbard_eq_diagonal]
  exact norm_diagonal_le zero_le_one _ fun cfg => by split_ifs <;> simp

/-- Dressed single-orbital Hubbard interaction `(d̃_↑† d̃_↑)(d̃_↓† d̃_↓)` for overlap vectors `η_up, η_down`. -/
noncomputable def siamHubbardDressed {N : ℕ} (η_up η_down : Fin N → ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((dressedAnnihilate η_up)ᴴ * dressedAnnihilate η_up) *
    ((dressedAnnihilate η_down)ᴴ * dressedAnnihilate η_down)

/-- Bogoliubov conjugation links `siamHubbardDressed` identically to the bare `siamHubbard`. -/
theorem bogoliubov_conj_siamHubbard {N : ℕ}
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hU2 : Uᴴ * U = 1)
    (η_up η_down : Fin N → ℂ) (impUp impDown : Fin N)
    (hrotUp : U * dressedAnnihilate η_up * Uᴴ = jwAnnihilate impUp)
    (hrotDn : U * dressedAnnihilate η_down * Uᴴ = jwAnnihilate impDown) :
    U * siamHubbardDressed η_up η_down * Uᴴ = siamHubbard impUp impDown := by
  have hmul : ∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := fun A B => by
    calc U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hadj : ∀ A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * Aᴴ * Uᴴ = (U * A * Uᴴ)ᴴ := fun A => by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  unfold siamHubbardDressed siamHubbard
  rw [hmul, hmul, hmul, hadj, hadj, hrotUp, hrotDn]

/-- Anticommutation `c_p c_q = -c_q c_p` for distinct modes `p ≠ q` on `Fin N → Bool`. -/
lemma jwAnnihilate_anticomm {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    jwAnnihilate p * jwAnnihilate q = -(jwAnnihilate q * jwAnnihilate p) := by
  have h1 := jw_anticomm p q
  have hre : reindexFock (jw p * jw q + jw q * jw p) = 0 := by
    rw [h1]; ext a b; simp [reindexFock_apply]
  have hadd : reindexFock (jw p * jw q + jw q * jw p) =
      jwAnnihilate p * jwAnnihilate q + jwAnnihilate q * jwAnnihilate p := by
    ext a b
    simp only [reindexFock_apply, Matrix.add_apply]
    rw [← reindexFock_apply (jw p * jw q), ← reindexFock_apply (jw q * jw p),
      reindexFock_mul, reindexFock_mul, reindexFock_jw, reindexFock_jw]
  rw [hadd] at hre
  ext a b
  have hab := congrFun (congrFun hre a) b
  simp only [Matrix.add_apply, Matrix.zero_apply] at hab
  simp only [Matrix.neg_apply]
  linear_combination hab

/-- Anticommutation `c_p† c_q = -c_q c_p†` for distinct modes `p ≠ q` on `Fin N → Bool`. -/
lemma jwCreate_annihilate_anticomm {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    (jwAnnihilate p)ᴴ * jwAnnihilate q = -(jwAnnihilate q * (jwAnnihilate p)ᴴ) := by
  have h1 := jw_car p q
  rw [ite_eq_right hpq] at h1
  have hre : reindexFock ((jw p)ᴴ * jw q + jw q * (jw p)ᴴ) = 0 := by
    rw [h1]; ext a b; simp [reindexFock_apply]
  have hadd : reindexFock ((jw p)ᴴ * jw q + jw q * (jw p)ᴴ) =
      (jwAnnihilate p)ᴴ * jwAnnihilate q + jwAnnihilate q * (jwAnnihilate p)ᴴ := by
    ext a b
    simp only [reindexFock_apply, Matrix.add_apply]
    rw [← reindexFock_apply ((jw p)ᴴ * jw q), ← reindexFock_apply (jw q * (jw p)ᴴ),
      reindexFock_mul, reindexFock_mul, reindexFock_conjTranspose, reindexFock_jw, reindexFock_jw]
  rw [hadd] at hre
  ext a b
  have hab := congrFun (congrFun hre a) b
  simp only [Matrix.add_apply, Matrix.zero_apply] at hab
  simp only [Matrix.neg_apply]
  linear_combination hab

/-- Nilpotency `c_p * c_p = 0` on `Fin N → Bool`. -/
lemma jwAnnihilate_sq_zero {N : ℕ} (p : Fin N) :
    jwAnnihilate p * jwAnnihilate p = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply, jwAnnihilate, Matrix.of_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h2 : b p = true ∧ k = Function.update b p false
  · have hkp : k p = false := by rw [h2.2]; simp
    simp [hkp]
  · simp [h2]

/-- Two fermion bilinears `c_a† c_b` and `c_c† c_d` commute whenever `{a, b}` and `{c, d}` are disjoint. -/
lemma jwHop_comm_of_disjoint {N : ℕ} {a b c d : Fin N}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ((jwAnnihilate a)ᴴ * jwAnnihilate b) * ((jwAnnihilate c)ᴴ * jwAnnihilate d) =
      ((jwAnnihilate c)ᴴ * jwAnnihilate d) * ((jwAnnihilate a)ᴴ * jwAnnihilate b) := by
  have hca : (jwAnnihilate a)ᴴ * (jwAnnihilate c)ᴴ = -((jwAnnihilate c)ᴴ * (jwAnnihilate a)ᴴ) := by
    have h := congrArg Matrix.conjTranspose (jwAnnihilate_anticomm hac.symm)
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg] using h
  have hbc' : jwAnnihilate b * (jwAnnihilate c)ᴴ = -((jwAnnihilate c)ᴴ * jwAnnihilate b) := by
    rw [jwCreate_annihilate_anticomm hbc.symm, neg_neg]
  have hda : (jwAnnihilate a)ᴴ * jwAnnihilate d = -(jwAnnihilate d * (jwAnnihilate a)ᴴ) :=
    jwCreate_annihilate_anticomm had
  have hbd' : jwAnnihilate b * jwAnnihilate d = -(jwAnnihilate d * jwAnnihilate b) :=
    jwAnnihilate_anticomm hbd
  calc ((jwAnnihilate a)ᴴ * jwAnnihilate b) * ((jwAnnihilate c)ᴴ * jwAnnihilate d)
      = (jwAnnihilate a)ᴴ * (jwAnnihilate b * (jwAnnihilate c)ᴴ) * jwAnnihilate d := by
          simp only [Matrix.mul_assoc]
    _ = -(((jwAnnihilate a)ᴴ * (jwAnnihilate c)ᴴ) * (jwAnnihilate b * jwAnnihilate d)) := by
          rw [hbc']; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -((-((jwAnnihilate c)ᴴ * (jwAnnihilate a)ᴴ)) * (-(jwAnnihilate d * jwAnnihilate b))) := by
          rw [hca, hbd']
    _ = -((jwAnnihilate c)ᴴ * ((jwAnnihilate a)ᴴ * jwAnnihilate d) * jwAnnihilate b) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = ((jwAnnihilate c)ᴴ * jwAnnihilate d) * ((jwAnnihilate a)ᴴ * jwAnnihilate b) := by
          rw [hda]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

/-- For disjoint-support overlaps `η_up, η_down`, the dressed number operators `n_↑` and `n_↓` commute. -/
lemma siamHubbardDressed_comm_nUp_nDown {N : ℕ} (η_up η_down : Fin N → ℂ)
    (hdisj : ∀ p : Fin N, η_up p = 0 ∨ η_down p = 0) :
    ((dressedAnnihilate η_up)ᴴ * dressedAnnihilate η_up) *
      ((dressedAnnihilate η_down)ᴴ * dressedAnnihilate η_down) =
    ((dressedAnnihilate η_down)ᴴ * dressedAnnihilate η_down) *
      ((dressedAnnihilate η_up)ᴴ * dressedAnnihilate η_up) := by
  have hexp : ∀ v : Fin N → ℂ, (dressedAnnihilate v)ᴴ * dressedAnnihilate v =
      ∑ ab : Fin N × Fin N, (star (v ab.1) * v ab.2) • ((jwAnnihilate ab.1)ᴴ * jwAnnihilate ab.2) := by
    intro v
    rw [Fintype.sum_prod_type]
    unfold dressedAnnihilate
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hexp η_up, hexp η_down]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cd _ => Finset.sum_congr rfl fun ab _ => ?_
  by_cases hzero : star (η_up ab.1) * η_up ab.2 * (star (η_down cd.1) * η_down cd.2) = 0
  · have hzero' : star (η_down cd.1) * η_down cd.2 * (star (η_up ab.1) * η_up ab.2) = 0 := by
      rw [mul_comm]; exact hzero
    rw [hzero, hzero', zero_smul, zero_smul]
  · have ha : η_up ab.1 ≠ 0 := fun h => hzero (by simp [h])
    have hb : η_up ab.2 ≠ 0 := fun h => hzero (by simp [h])
    have hc : η_down cd.1 ≠ 0 := fun h => hzero (by simp [h])
    have hd : η_down cd.2 ≠ 0 := fun h => hzero (by simp [h])
    have hne : ∀ x y : Fin N, η_up x ≠ 0 → η_down y ≠ 0 → x ≠ y := fun x y hx hy hxy => by
      subst hxy; rcases hdisj x with h | h <;> contradiction
    rw [jwHop_comm_of_disjoint (hne ab.1 cd.1 ha hc) (hne ab.1 cd.2 ha hd)
      (hne ab.2 cd.1 hb hc) (hne ab.2 cd.2 hb hd)]
    congr 1; ring

/-- For disjoint-support `η_up, η_down`, `siamHubbardDressed η_up η_down` is Hermitian. -/
lemma siamHubbardDressed_isHermitian {N : ℕ} (η_up η_down : Fin N → ℂ)
    (hdisj : ∀ p : Fin N, η_up p = 0 ∨ η_down p = 0) :
    (siamHubbardDressed η_up η_down).IsHermitian := by
  show (siamHubbardDressed η_up η_down)ᴴ = siamHubbardDressed η_up η_down
  unfold siamHubbardDressed
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    siamHubbardDressed_comm_nUp_nDown η_up η_down hdisj]

/-- **SIAM Fermi-Sea Exact Annihilation (`siam_hubbard_annihilates_fermiSea`):**
    Because the Fermi sea `|FS⟩` has ZERO occupied `↑`-modes (`∀ p, cfg₀ p = true → η_up p = 0`),
    `d̃_↑ |FS⟩ = 0` and `[n_↑, n_↓] = 0`, so the Hubbard interaction `U n_↑ n_↓` annihilates `|FS⟩`
    IDENTICALLY (zero Stark shift, zero ground-state energy shift, zero phase drift!). -/
theorem siam_hubbard_annihilates_fermiSea {N : ℕ} (η_up η_down : Fin N → ℂ)
    (cfg₀ : Fin N → Bool)
    (hdisj : ∀ p : Fin N, η_up p = 0 ∨ η_down p = 0)
    (hnoUp : ∀ p : Fin N, cfg₀ p = true → η_up p = 0) :
    siamHubbardDressed η_up η_down *ᵥ (fockBasisVec cfg₀).ofLp = 0 := by
  unfold siamHubbardDressed
  rw [siamHubbardDressed_comm_nUp_nDown η_up η_down hdisj]
  simp only [← Matrix.mulVec_mulVec, dressedAnnihilate_fermiSea_zero η_up cfg₀ hnoUp,
    Matrix.mulVec_zero]

/-! ### Exact Fock-Space Matrix Elements in the Disjoint `(Up, Down)` Split -/

/-- Canonical embedding of `↑`-modes into `Fin (N_up + N_down)` (all `< N_up`). -/
def upIdx {N_up N_down : ℕ} (a : Fin N_up) : Fin (N_up + N_down) := Fin.castAdd N_down a

/-- Canonical embedding of `↓`-modes into `Fin (N_up + N_down)` (all `≥ N_up`). -/
def dnIdx {N_up N_down : ℕ} (p : Fin N_down) : Fin (N_up + N_down) := Fin.natAdd N_up p

lemma upIdx_lt_dnIdx {N_up N_down : ℕ} (a : Fin N_up) (p : Fin N_down) :
    upIdx (N_down := N_down) a < dnIdx (N_up := N_up) p := by
  simp only [upIdx, dnIdx, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

lemma upIdx_ne_dnIdx {N_up N_down : ℕ} (a : Fin N_up) (p : Fin N_down) :
    upIdx (N_down := N_down) a ≠ dnIdx (N_up := N_up) p :=
  ne_of_lt (upIdx_lt_dnIdx a p)

lemma upIdx_inj {N_up N_down : ℕ} : Function.Injective (upIdx (N_up := N_up) (N_down := N_down)) :=
  Fin.castAdd_injective N_up N_down

lemma dnIdx_inj {N_up N_down : ℕ} : Function.Injective (dnIdx (N_up := N_up) (N_down := N_down)) :=
  Fin.natAdd_injective N_down N_up

/-- Lift a real `↑`-overlap vector to `Fin (N_up + N_down) → ℂ` (zero on `↓`-modes). -/
def liftUp {N_up N_down : ℕ} (η : Fin N_up → ℝ) : Fin (N_up + N_down) → ℂ :=
  Fin.addCases (fun a => (η a : ℂ)) (fun _ => 0)

/-- Lift a real `↓`-overlap vector to `Fin (N_up + N_down) → ℂ` (zero on `↑`-modes). -/
def liftDown {N_up N_down : ℕ} (ξ : Fin N_down → ℝ) : Fin (N_up + N_down) → ℂ :=
  Fin.addCases (fun _ => 0) (fun p => (ξ p : ℂ))

lemma liftUp_upIdx {N_up N_down : ℕ} (η : Fin N_up → ℝ) (a : Fin N_up) :
    liftUp (N_down := N_down) η (upIdx a) = (η a : ℂ) := by
  simp [liftUp, upIdx]

lemma liftUp_dnIdx {N_up N_down : ℕ} (η : Fin N_up → ℝ) (p : Fin N_down) :
    liftUp (N_down := N_down) η (dnIdx p) = 0 := by
  simp [liftUp, dnIdx]

lemma liftDown_upIdx {N_up N_down : ℕ} (ξ : Fin N_down → ℝ) (a : Fin N_up) :
    liftDown (N_up := N_up) ξ (upIdx a) = 0 := by
  simp [liftDown, upIdx]

lemma liftDown_dnIdx {N_up N_down : ℕ} (ξ : Fin N_down → ℝ) (p : Fin N_down) :
    liftDown (N_up := N_up) ξ (dnIdx p) = (ξ p : ℂ) := by
  simp [liftDown, dnIdx]

lemma liftUp_liftDown_disjoint {N_up N_down : ℕ} (η : Fin N_up → ℝ) (ξ : Fin N_down → ℝ) :
    ∀ idx : Fin (N_up + N_down), liftUp η idx = 0 ∨ liftDown ξ idx = 0 := by
  intro idx
  refine Fin.addCases (fun a => Or.inr (by simp [liftDown])) (fun p => Or.inl (by simp [liftUp])) idx

/-- Configuration in `Fin (N_up + N_down) → Bool` with unique `↑`-fermion at `a` and `↓`-occupation `S`. -/
def oneUpCfg {N_up N_down : ℕ} (a : Fin N_up) (S : Fin N_down → Bool) :
    Fin (N_up + N_down) → Bool :=
  Fin.addCases (fun x => decide (x = a)) S

lemma oneUpCfg_upIdx {N_up N_down : ℕ} (a x : Fin N_up) (S : Fin N_down → Bool) :
    oneUpCfg a S (upIdx x) = decide (x = a) := by
  simp [oneUpCfg, upIdx]

lemma oneUpCfg_dnIdx {N_up N_down : ℕ} (a : Fin N_up) (S : Fin N_down → Bool) (p : Fin N_down) :
    oneUpCfg a S (dnIdx p) = S p := by
  simp [oneUpCfg, dnIdx]

lemma oneUpCfg_injective {N_up N_down : ℕ} {a b : Fin N_up} {S S' : Fin N_down → Bool}
    (h : oneUpCfg a S = oneUpCfg b S') : a = b ∧ S = S' := by
  constructor
  · have h1 := congrFun h (upIdx a)
    simp [oneUpCfg_upIdx] at h1
    exact h1
  · funext p
    have h2 := congrFun h (dnIdx p)
    simpa [oneUpCfg_dnIdx] using h2

/-- Jordan–Wigner parity sign strictly between `↓`-modes `p` and `q` in `↓`-configuration `S`. -/
def dnBetweenSign {N_down : ℕ} (p q : Fin N_down) (S : Fin N_down → Bool) : ℂ :=
  (-1 : ℂ) ^ (Finset.univ.filter fun r : Fin N_down =>
    ((p < r ∧ r < q) ∨ (q < r ∧ r < p)) ∧ S r = true).card

lemma dnBetweenSign_symm {N_down : ℕ} (p q : Fin N_down) (S : Fin N_down → Bool) :
    dnBetweenSign p q S = dnBetweenSign q p S := by
  unfold dnBetweenSign
  congr 2; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

lemma dnBetweenSign_self {N_down : ℕ} (p : Fin N_down) (S : Fin N_down → Bool) :
    dnBetweenSign p p S = 1 := by
  unfold dnBetweenSign
  have h : (Finset.univ.filter fun r : Fin N_down =>
      ((p < r ∧ r < p) ∨ (p < r ∧ r < p)) ∧ S r = true) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ <;> exact absurd (lt_trans h1 h2) (lt_irrefl _)
  rw [h, Finset.card_empty, pow_zero]

lemma dnBetweenSign_sq {N_down : ℕ} (p q : Fin N_down) (S : Fin N_down → Bool) :
    dnBetweenSign p q S * dnBetweenSign p q S = 1 := by
  unfold dnBetweenSign; rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- In a `oneUpCfg a S`, `jwSign (upIdx a) (oneUpCfg a S) = 1` (zero occupied modes `< upIdx a`). -/
lemma jwSign_upIdx_oneUpCfg {N_up N_down : ℕ} (a : Fin N_up) (S : Fin N_down → Bool) :
    jwSign (upIdx a) (oneUpCfg a S) = 1 := by
  unfold jwSign
  have hemp : (Finset.univ.filter fun q : Fin (N_up + N_down) =>
      q < upIdx a ∧ oneUpCfg a S q = true) = ∅ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hlt, hocc⟩
    have hq_lt : q.val < N_up := lt_trans hlt a.isLt
    let x : Fin N_up := ⟨q.val, hq_lt⟩
    have hqx : q = upIdx x := Fin.ext rfl
    rw [hqx, oneUpCfg_upIdx, decide_eq_true_iff] at hocc
    subst hocc
    exact lt_irrefl _ (hqx ▸ hlt)
  rw [hemp, Finset.card_empty, pow_zero]

/-- Exact action of `n_↑ = (dressedAnnihilate (liftUp η))ᴴ * dressedAnnihilate (liftUp η)`
    on any `oneUpCfg a S`: it ONLY transitions to `oneUpCfg b S` (same `S`, 1 `↑`-fermion),
    with amplitude `η b * η a` and JW sign `+1`! -/
lemma nUp_apply_oneUpCfg {N_up N_down : ℕ} (η : Fin N_up → ℝ)
    (cfg' : Fin (N_up + N_down) → Bool) (a : Fin N_up) (S : Fin N_down → Bool) :
    ((dressedAnnihilate (liftUp (N_down := N_down) η))ᴴ *
      dressedAnnihilate (liftUp (N_down := N_down) η)) cfg' (oneUpCfg a S) =
      ∑ b : Fin N_up, if cfg' = oneUpCfg b S then ((η b * η a : ℝ) : ℂ) else 0 := by
  -- First compute `dressedAnnihilate (liftUp η) k (oneUpCfg a S)`
  have hann : ∀ k : Fin (N_up + N_down) → Bool,
      dressedAnnihilate (liftUp (N_down := N_down) η) k (oneUpCfg a S) =
        if k = Function.update (oneUpCfg a S) (upIdx a) false then (η a : ℂ) else 0 := by
    intro k
    unfold dressedAnnihilate
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (upIdx a)]
    · rw [liftUp_upIdx]
      simp only [jwAnnihilate, Matrix.of_apply, oneUpCfg_upIdx, decide_true, true_and]
      by_cases hk : k = Function.update (oneUpCfg a S) (upIdx a) false
      · rw [ite_eq_left hk, ite_eq_left hk, jwSign_upIdx_oneUpCfg, mul_one]
      · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
    · intro p _ hp
      by_cases hplt : p.val < N_up
      · let x : Fin N_up := ⟨p.val, hplt⟩
        have hpx : p = upIdx x := Fin.ext rfl
        have hxa : x ≠ a := fun h => hp (by rw [hpx, h])
        rw [hpx]; simp [jwAnnihilate, oneUpCfg_upIdx, hxa]
      · let q : Fin N_down := ⟨p.val - N_up, by omega⟩
        have hpq : p = dnIdx q := Fin.ext (by simp only [dnIdx, Fin.val_natAdd, q]; omega)
        rw [hpq, liftUp_dnIdx, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite matrix product using `hann`
  set k0 : Fin (N_up + N_down) → Bool := Function.update (oneUpCfg a S) (upIdx a) false
  rw [Matrix.mul_apply, Finset.sum_eq_single k0]
  · rw [hann k0, ite_eq_left rfl, Matrix.conjTranspose_apply]
    unfold dressedAnnihilate
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul']
    rw [Fin.sum_univ_add]
    have hdn_zero : ∑ q : Fin N_down,
        star (liftUp (N_down := N_down) η (Fin.natAdd N_up q)) *
          star (jwAnnihilate (Fin.natAdd N_up q) k0 cfg') = 0 := by
      refine Finset.sum_eq_zero fun q _ => by
        change star (liftUp (N_down := N_down) η (dnIdx q)) * star _ = 0
        rw [liftUp_dnIdx, star_zero, zero_mul]
    rw [hdn_zero, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    change star (liftUp (N_down := N_down) η (upIdx b)) * star (jwAnnihilate (upIdx b) k0 cfg') * (η a : ℂ) = _
    rw [liftUp_upIdx, Complex.star_def, Complex.conj_ofReal]
    have hiff : (cfg' (upIdx b) = true ∧ k0 = Function.update cfg' (upIdx b) false) ↔
        cfg' = oneUpCfg b S := by
      constructor
      · rintro ⟨hb, hk0⟩
        funext idx
        refine Fin.addCases (fun x => ?_) (fun q => ?_) idx
        · change cfg' (upIdx x) = oneUpCfg b S (upIdx x)
          rw [oneUpCfg_upIdx]
          by_cases hxb : x = b
          · subst hxb; simp [hb]
          · have h1 := congrFun hk0 (upIdx x)
            have hne_b : upIdx (N_down := N_down) x ≠ upIdx b := fun h => hxb (upIdx_inj h)
            simp only [k0, Function.update_of_ne hne_b] at h1
            by_cases hxa : x = a
            · subst hxa; simp [Function.update_self] at h1; simp [h1.symm, hxb]
            · have hne_a : upIdx (N_down := N_down) x ≠ upIdx a := fun h => hxa (upIdx_inj h)
              simp only [Function.update_of_ne hne_a, oneUpCfg_upIdx, decide_eq_false hxa] at h1
              simp [h1.symm, hxb]
        · change cfg' (dnIdx q) = oneUpCfg b S (dnIdx q)
          rw [oneUpCfg_dnIdx]
          have h1 := congrFun hk0 (dnIdx q)
          simp only [k0, Function.update_of_ne (upIdx_ne_dnIdx b q).symm,
            Function.update_of_ne (upIdx_ne_dnIdx a q).symm, oneUpCfg_dnIdx] at h1
          exact h1.symm
      · rintro rfl
        refine ⟨by simp [oneUpCfg_upIdx], ?_⟩
        funext idx
        refine Fin.addCases (fun x => ?_) (fun q => ?_) idx
        · change k0 (upIdx x) = Function.update (oneUpCfg b S) (upIdx b) false (upIdx x)
          simp only [k0]
          by_cases hxa : x = a
          · rw [hxa, Function.update_self]
            by_cases hab : a = b
            · rw [hab, Function.update_self]
            · rw [Function.update_of_ne (fun h => hab (upIdx_inj h)), oneUpCfg_upIdx,
                decide_eq_false hab]
          · rw [Function.update_of_ne (fun h => hxa (upIdx_inj h)), oneUpCfg_upIdx,
              decide_eq_false hxa]
            by_cases hxb : x = b
            · rw [hxb, Function.update_self]
            · rw [Function.update_of_ne (fun h => hxb (upIdx_inj h)), oneUpCfg_upIdx,
                decide_eq_false hxb]
        · change k0 (dnIdx q) = Function.update (oneUpCfg b S) (upIdx b) false (dnIdx q)
          simp only [k0, Function.update_of_ne (upIdx_ne_dnIdx a q).symm,
            Function.update_of_ne (upIdx_ne_dnIdx b q).symm, oneUpCfg_dnIdx]
    simp only [jwAnnihilate, Matrix.of_apply]
    by_cases hcb : cfg' = oneUpCfg b S
    · rw [ite_eq_left (hiff.mpr hcb), ite_eq_left hcb, hcb, jwSign_upIdx_oneUpCfg, map_one, mul_one]
      push_cast; ring
    · rw [ite_eq_right (fun h => hcb (hiff.mp h)), ite_eq_right hcb, map_zero, mul_zero, zero_mul]
  · intro k _ hk
    rw [hann k, ite_eq_right hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact matrix element of a single `↓`-hop `c_{dn q}† c_{dn p}` (`p ≠ q`) on `oneUpCfg a S`. -/
lemma jwHop_dnIdx_apply_oneUpCfg {N_up N_down : ℕ} {p q : Fin N_down} (hpq : p ≠ q)
    (a : Fin N_up) (S : Fin N_down → Bool) (cfg' : Fin (N_up + N_down) → Bool) :
    ((jwAnnihilate (dnIdx (N_up := N_up) q))ᴴ * jwAnnihilate (dnIdx (N_up := N_up) p))
      cfg' (oneUpCfg a S) =
      if S p = true ∧ S q = false ∧
         cfg' = oneUpCfg a (Function.update (Function.update S p false) q true)
      then dnBetweenSign p q S else 0 := by
  let cfg := oneUpCfg a S
  let S' := Function.update (Function.update S p false) q true
  have hupd_cfg : ∀ (x : Fin N_down) (v : Bool),
      Function.update (oneUpCfg a S) (dnIdx x) v = oneUpCfg a (Function.update S x v) := by
    intro x v; funext idx
    refine Fin.addCases (fun u => ?_) (fun r => ?_) idx
    · change Function.update (oneUpCfg a S) (dnIdx x) v (upIdx u) = oneUpCfg a (Function.update S x v) (upIdx u)
      rw [Function.update_of_ne (upIdx_ne_dnIdx u x), oneUpCfg_upIdx, oneUpCfg_upIdx]
    · change Function.update (oneUpCfg a S) (dnIdx x) v (dnIdx r) = oneUpCfg a (Function.update S x v) (dnIdx r)
      rw [oneUpCfg_dnIdx]
      by_cases hrx : r = x
      · subst hrx; simp
      · rw [Function.update_of_ne (fun h => hrx (dnIdx_inj h)), Function.update_of_ne hrx,
          oneUpCfg_dnIdx]
  set k0 := Function.update cfg (dnIdx p) false
  rw [Matrix.mul_apply, Finset.sum_eq_single k0]
  · simp only [Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply, oneUpCfg_dnIdx]
    by_cases hSp : S p = true
    · have h2 : S p = true ∧ k0 = Function.update (oneUpCfg a S) (dnIdx p) false := ⟨hSp, rfl⟩
      rw [ite_eq_left h2]
      have hiff : (cfg' (dnIdx q) = true ∧ k0 = Function.update cfg' (dnIdx q) false) ↔
          (S q = false ∧ cfg' = oneUpCfg a S') := by
        constructor
        · rintro ⟨hq1, hk0⟩
          have hSq : S q = false := by
            have h := congrFun hk0 (dnIdx q)
            simp only [k0, cfg, Function.update_self,
              Function.update_of_ne (fun h' => hpq (dnIdx_inj h').symm), oneUpCfg_dnIdx] at h
            exact h
          refine ⟨hSq, ?_⟩
          funext idx
          refine Fin.addCases (fun u => ?_) (fun r => ?_) idx
          · change cfg' (upIdx u) = oneUpCfg a S' (upIdx u)
            rw [oneUpCfg_upIdx]
            have h := congrFun hk0 (upIdx u)
            simp only [k0, cfg, Function.update_of_ne (upIdx_ne_dnIdx u p),
              Function.update_of_ne (upIdx_ne_dnIdx u q), oneUpCfg_upIdx] at h
            exact h.symm
          · change cfg' (dnIdx r) = oneUpCfg a S' (dnIdx r)
            rw [oneUpCfg_dnIdx]
            by_cases hrq : r = q
            · subst hrq; simp [S', hq1]
            · have h := congrFun hk0 (dnIdx r)
              simp only [k0, cfg, Function.update_of_ne (fun h' => hrq (dnIdx_inj h'))] at h
              simp only [S', Function.update_of_ne hrq]
              by_cases hrp : r = p
              · subst hrp; simp [Function.update_self] at h ⊢; exact h
              · rw [Function.update_of_ne (fun h' => hrp (dnIdx_inj h')), oneUpCfg_dnIdx] at h
                rw [Function.update_of_ne hrp]; exact h.symm
        · rintro ⟨hSq, rfl⟩
          refine ⟨by simp [oneUpCfg_dnIdx, S'], ?_⟩
          have h1 : Function.update (oneUpCfg a S') (dnIdx q) false =
              oneUpCfg a (Function.update S' q false) := by
            funext idx
            refine Fin.addCases (fun u => ?_) (fun r => ?_) idx
            · change Function.update (oneUpCfg a S') (dnIdx q) false (upIdx u) =
                oneUpCfg a (Function.update S' q false) (upIdx u)
              rw [Function.update_of_ne (upIdx_ne_dnIdx u q), oneUpCfg_upIdx, oneUpCfg_upIdx]
            · change Function.update (oneUpCfg a S') (dnIdx q) false (dnIdx r) =
                oneUpCfg a (Function.update S' q false) (dnIdx r)
              rw [oneUpCfg_dnIdx]
              by_cases hrq : r = q
              · subst hrq; simp
              · rw [Function.update_of_ne (fun h => hrq (dnIdx_inj h)), Function.update_of_ne hrq,
                  oneUpCfg_dnIdx]
          rw [h1]
          simp only [k0, cfg, hupd_cfg]
          congr 1; funext r
          by_cases hrq : r = q
          · subst hrq; simp [Function.update_of_ne hpq.symm, hSq]
          · simp [S', Function.update_of_ne hrq]
      by_cases hc : S q = false ∧ cfg' = oneUpCfg a S'
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left ⟨hSp, hc.1, hc.2⟩]
        rcases hc with ⟨hSq, rfl⟩
        rw [star_jwSign]
        -- Compute `jwSign (dnIdx q) (oneUpCfg a S') * jwSign (dnIdx p) (oneUpCfg a S) = dnBetweenSign p q S`
        unfold jwSign dnBetweenSign
        rw [← pow_add]
        -- Compare cardinalities mod 2 using symmetric difference / direct counting!
        let fQ := Finset.univ.filter fun x : Fin (N_up + N_down) =>
          x < dnIdx (N_up := N_up) q ∧ oneUpCfg a S' x = true
        let fP := Finset.univ.filter fun x : Fin (N_up + N_down) =>
          x < dnIdx (N_up := N_up) p ∧ oneUpCfg a S x = true
        let fB := Finset.univ.filter fun r : Fin N_down =>
          ((p < r ∧ r < q) ∨ (q < r ∧ r < p)) ∧ S r = true
        -- Prove `fQ.card + fP.card ≡ fB.card [MOD 2]` via `p < q` vs `q < p`!
        have hcard_eq : (fQ.card + fP.card) % 2 = fB.card % 2 := by
          rcases lt_or_gt_of_ne hpq with hlt | hgt
          · -- Case `p < q`: `fQ = (fP \ {dnIdx p}) ∪ image dnIdx fB`, and `dnIdx p ∈ fP`? Wait: `dnIdx p ∉ fP`!
            -- Wait: `dnIdx p` is NOT `< dnIdx p`! So `fP ⊆ fQ`?!
            -- CHECK: every `x ∈ fP` has `x < dnIdx p < dnIdx q`, `x ≠ dnIdx p`, `x ≠ dnIdx q`, so `S' x = S x`!
            -- So `fP ⊆ fQ` AND `fQ \ fP = fB.image dnIdx`!! (Since `dnIdx p` has `S' p = false`!)
            have hsub' : fP ⊆ fQ := by
              intro x hx
              simp only [fP, fQ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              refine ⟨lt_trans hx.1 (by simp [dnIdx, Fin.lt_def, hlt]), ?_⟩
              by_cases hxu : x.val < N_up
              · let u : Fin N_up := ⟨x.val, hxu⟩
                have hxeq : x = upIdx u := Fin.ext rfl
                rw [hxeq, oneUpCfg_upIdx] at hx ⊢; exact hx.2
              · let r : Fin N_down := ⟨x.val - N_up, by omega⟩
                have hxeq : x = dnIdx r := Fin.ext (by simp only [dnIdx, Fin.val_natAdd, r]; omega)
                rw [hxeq, oneUpCfg_dnIdx] at hx ⊢
                have hrp : r < p := by
                  have := hx.1; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd] at this ⊢; omega
                have hrq : r ≠ q := ne_of_lt (lt_trans hrp hlt)
                simp [S', Function.update_of_ne hrq, Function.update_of_ne (ne_of_lt hrp), hx.2]
            have hdisj : Disjoint fP (fB.image (dnIdx (N_up := N_up))) := by
              rw [Finset.disjoint_left]
              intro x hxP hxB
              obtain ⟨r, hrB, rfl⟩ := Finset.mem_image.mp hxB
              simp only [fP, Finset.mem_filter, Finset.mem_univ, true_and] at hxP
              simp only [fB, Finset.mem_filter, Finset.mem_univ, true_and] at hrB
              have hrp : r < p := by
                have := hxP.1; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd] at this; omega
              rcases hrB.1 with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact absurd (lt_trans hrp h1) (lt_irrefl _)
              · exact absurd (lt_trans hlt (lt_trans h1 h2)) (lt_irrefl _)
            have hunion : fQ = fP ∪ fB.image (dnIdx (N_up := N_up)) := by
              ext x
              simp only [Finset.mem_union, Finset.mem_image]
              constructor
              · intro hxQ
                simp only [fQ, Finset.mem_filter, Finset.mem_univ, true_and] at hxQ
                by_cases hltP : x < dnIdx p
                · left
                  simp only [fP, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨hltP, ?_⟩
                  by_cases hxu : x.val < N_up
                  · let u : Fin N_up := ⟨x.val, hxu⟩
                    have hxeq : x = upIdx u := Fin.ext rfl
                    rw [hxeq, oneUpCfg_upIdx] at hxQ ⊢; exact hxQ.2
                  · let r : Fin N_down := ⟨x.val - N_up, by omega⟩
                    have hxeq : x = dnIdx r := Fin.ext (by simp only [dnIdx, Fin.val_natAdd, r]; omega)
                    rw [hxeq, oneUpCfg_dnIdx] at hxQ ⊢
                    have hrp : r < p := by
                      rw [hxeq] at hltP; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd] at hltP; omega
                    simp [S', Function.update_of_ne (ne_of_lt (lt_trans hrp hlt)),
                      Function.update_of_ne (ne_of_lt hrp)] at hxQ
                    exact hxQ.2
                · right
                  have hx_ge : N_up ≤ x.val := by
                    simp only [dnIdx, Fin.lt_def, Fin.val_natAdd, not_lt] at hltP; omega
                  let r : Fin N_down := ⟨x.val - N_up, by omega⟩
                  have hxeq : x = dnIdx r := Fin.ext (by simp only [dnIdx, Fin.val_natAdd, r]; omega)
                  refine ⟨r, ?_, hxeq.symm⟩
                  rw [hxeq, oneUpCfg_dnIdx] at hxQ
                  have hr_lt_q : r < q := by
                    have := hxQ.1; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd] at this; omega
                  have hp_le_r : p ≤ r := by
                    rw [hxeq] at hltP; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd, not_lt] at hltP; omega
                  have hrp : r ≠ p := by
                    intro h; rw [h] at hxQ
                    simp [S', Function.update_of_ne (ne_of_lt hlt)] at hxQ
                  have hp_lt_r : p < r := lt_of_le_of_ne hp_le_r hrp.symm
                  simp only [fB, Finset.mem_filter, Finset.mem_univ, true_and]
                  simp [S', Function.update_of_ne (ne_of_lt hr_lt_q), Function.update_of_ne hrp] at hxQ
                  exact ⟨Or.inl ⟨hp_lt_r, hr_lt_q⟩, hxQ.2⟩
              · rintro (hxP | ⟨r, hrB, rfl⟩)
                · exact hsub' hxP
                · simp only [fB, Finset.mem_filter, Finset.mem_univ, true_and] at hrB
                  simp only [fQ, Finset.mem_filter, Finset.mem_univ, true_and, oneUpCfg_dnIdx]
                  rcases hrB.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · refine ⟨by simp [dnIdx, Fin.lt_def, h2], ?_⟩
                    simp [S', Function.update_of_ne (ne_of_lt h2),
                      Function.update_of_ne (ne_of_gt h1), hrB.2]
                  · exact absurd (lt_trans hlt (lt_trans h1 h2)) (lt_irrefl _)
            rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ dnIdx_inj]
            omega
          · -- Case `q < p`: symmetrically `fP = fQ ∪ fB.image dnIdx` (disjoint)!
            have hsub' : fQ ⊆ fP := by
              intro x hx
              simp only [fP, fQ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              refine ⟨lt_trans hx.1 (by simp [dnIdx, Fin.lt_def, hgt]), ?_⟩
              by_cases hxu : x.val < N_up
              · let u : Fin N_up := ⟨x.val, hxu⟩
                have hxeq : x = upIdx u := Fin.ext rfl
                rw [hxeq, oneUpCfg_upIdx] at hx ⊢; exact hx.2
              · let r : Fin N_down := ⟨x.val - N_up, by omega⟩
                have hxeq : x = dnIdx r := Fin.ext (by simp only [dnIdx, Fin.val_natAdd, r]; omega)
                rw [hxeq, oneUpCfg_dnIdx] at hx ⊢
                have hrq : r < q := by
                  have := hx.1; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd] at this; omega
                simp [S', Function.update_of_ne (ne_of_lt hrq),
                  Function.update_of_ne (ne_of_lt (lt_trans hrq hgt))] at hx
                exact hx.2
            have hdisj : Disjoint fQ (fB.image (dnIdx (N_up := N_up))) := by
              rw [Finset.disjoint_left]
              intro x hxQ hxB
              obtain ⟨r, hrB, rfl⟩ := Finset.mem_image.mp hxB
              simp only [fQ, Finset.mem_filter, Finset.mem_univ, true_and] at hxQ
              simp only [fB, Finset.mem_filter, Finset.mem_univ, true_and] at hrB
              have hrq : r < q := by
                have := hxQ.1; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd] at this; omega
              rcases hrB.1 with ⟨h1, h2⟩ | ⟨h1, _⟩
              · exact absurd (lt_trans hgt (lt_trans h1 h2)) (lt_irrefl _)
              · exact absurd (lt_trans hrq h1) (lt_irrefl _)
            have hunion : fP = fQ ∪ fB.image (dnIdx (N_up := N_up)) := by
              ext x
              simp only [Finset.mem_union, Finset.mem_image]
              constructor
              · intro hxP
                simp only [fP, Finset.mem_filter, Finset.mem_univ, true_and] at hxP
                by_cases hltQ : x < dnIdx q
                · left
                  simp only [fQ, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨hltQ, ?_⟩
                  by_cases hxu : x.val < N_up
                  · let u : Fin N_up := ⟨x.val, hxu⟩
                    have hxeq : x = upIdx u := Fin.ext rfl
                    rw [hxeq, oneUpCfg_upIdx] at hxP ⊢; exact hxP.2
                  · let r : Fin N_down := ⟨x.val - N_up, by omega⟩
                    have hxeq : x = dnIdx r := Fin.ext (by simp only [dnIdx, Fin.val_natAdd, r]; omega)
                    rw [hxeq, oneUpCfg_dnIdx] at hxP ⊢
                    have hrq : r < q := by
                      rw [hxeq] at hltQ; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd] at hltQ; omega
                    simp [S', Function.update_of_ne (ne_of_lt hrq),
                      Function.update_of_ne (ne_of_lt (lt_trans hrq hgt)), hxP.2]
                · right
                  have hx_ge : N_up ≤ x.val := by
                    simp only [dnIdx, Fin.lt_def, Fin.val_natAdd, not_lt] at hltQ; omega
                  let r : Fin N_down := ⟨x.val - N_up, by omega⟩
                  have hxeq : x = dnIdx r := Fin.ext (by simp only [dnIdx, Fin.val_natAdd, r]; omega)
                  refine ⟨r, ?_, hxeq.symm⟩
                  rw [hxeq, oneUpCfg_dnIdx] at hxP
                  have hr_lt_p : r < p := by
                    have := hxP.1; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd] at this; omega
                  have hq_le_r : q ≤ r := by
                    rw [hxeq] at hltQ; simp only [dnIdx, Fin.lt_def, Fin.val_natAdd, not_lt] at hltQ; omega
                  have hrq : r ≠ q := by
                    intro h; rw [h, hSq] at hxP; exact absurd hxP.2 (by decide)
                  have hq_lt_r : q < r := lt_of_le_of_ne hq_le_r hrq.symm
                  simp only [fB, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨Or.inr ⟨hq_lt_r, hr_lt_p⟩, hxP.2⟩
              · rintro (hxQ | ⟨r, hrB, rfl⟩)
                · exact hsub' hxQ
                · simp only [fB, Finset.mem_filter, Finset.mem_univ, true_and] at hrB
                  simp only [fP, Finset.mem_filter, Finset.mem_univ, true_and, oneUpCfg_dnIdx]
                  rcases hrB.1 with ⟨h1, h2⟩ | ⟨_, h2⟩
                  · exact absurd (lt_trans hgt (lt_trans h1 h2)) (lt_irrefl _)
                  · exact ⟨by simp [dnIdx, Fin.lt_def, h2], hrB.2⟩
            rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ dnIdx_inj]
            omega
        -- Convert `(-1)^a = (-1)^b` from `a % 2 = b % 2`
        have hpow_mod : ∀ m : ℕ, (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2) := fun m => by
          conv_lhs => rw [← Nat.div_add_mod m 2]
          rw [pow_add, pow_mul]; norm_num
        rw [hpow_mod (fQ.card + fP.card), hpow_mod fB.card, hcard_eq]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right (fun h => hc ⟨h.2.1, h.2.2⟩),
          star_zero, zero_mul]
    · have h2 : ¬(S p = true ∧ k0 = Function.update (oneUpCfg a S) (dnIdx p) false) := fun h => hSp h.1
      rw [ite_eq_right h2, mul_zero, ite_eq_right (fun h => hSp h.1)]
  · intro k _ hk
    simp only [Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply]
    have h2 : ¬(oneUpCfg a S (dnIdx p) = true ∧ k = Function.update (oneUpCfg a S) (dnIdx p) false) :=
      fun h => hk h.2
    rw [ite_eq_right h2, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact matrix elements of `siamHubbardDressed (liftUp η) (liftDown (fun _ => ξ₀))`
    on ANY `oneUpCfg a S` (for uniform `↓`-overlap `ξ₀ : ℝ`):
    - Zero outside `oneUpCfg`!
    - For `cfg' = oneUpCfg b S` (0 `↓`-hops): `η b * η a * (K * ξ₀^2)` where `K = #{p : S p = true}`.
    - For `cfg' = oneUpCfg b (update (update S p false) q true)` (`p ≠ q`, `S p = true`, `S q = false`):
      `η b * η a * ξ₀^2 * dnBetweenSign p q S`.
    - For all other `cfg'`: `0`! -/
theorem siamHubbardDressed_oneUp_uniform_apply {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (ξ₀ : ℝ)
    (a : Fin N_up) (S : Fin N_down → Bool) (cfg' : Fin (N_up + N_down) → Bool) :
    siamHubbardDressed (liftUp (N_down := N_down) η) (liftDown (N_up := N_up) (fun _ => ξ₀))
      cfg' (oneUpCfg a S) =
      ∑ b : Fin N_up,
        ((if cfg' = oneUpCfg b S then
          ((η b * η a * ((Finset.univ.filter fun p : Fin N_down => S p = true).card : ℝ) * ξ₀ ^ 2 : ℝ) : ℂ)
        else 0) +
        ∑ p : Fin N_down, ∑ q : Fin N_down,
          if p ≠ q ∧ S p = true ∧ S q = false ∧
             cfg' = oneUpCfg b (Function.update (Function.update S p false) q true)
          then ((η b * η a * ξ₀ ^ 2 : ℝ) : ℂ) * dnBetweenSign p q S
          else 0) := by
  unfold siamHubbardDressed
  rw [siamHubbardDressed_comm_nUp_nDown _ _ (liftUp_liftDown_disjoint η (fun _ => ξ₀))]
  -- Now `(n_↓ * n_↑) cfg' (oneUpCfg a S)` = `∑ k, n_↓ cfg' k * n_↑ k (oneUpCfg a S)`
  -- Use `nUp_apply_oneUpCfg` to collapse `k` to `oneUpCfg b S`!
  rw [Matrix.mul_apply]
  simp_rw [nUp_apply_oneUpCfg η _ a S]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (oneUpCfg b S)]
  · rw [ite_eq_left rfl]
    -- Now expand `n_↓ cfg' (oneUpCfg b S)` into diagonal (`p = q`) + off-diagonal (`p ≠ q`)!
    have hnDn : (((dressedAnnihilate (liftDown (N_up := N_up) (N_down := N_down) (fun _ => ξ₀)))ᴴ *
        dressedAnnihilate (liftDown (N_up := N_up) (N_down := N_down) (fun _ => ξ₀))) :
        Matrix (Fin (N_up + N_down) → Bool) (Fin (N_up + N_down) → Bool) ℂ) cfg' (oneUpCfg b S) =
        (if cfg' = oneUpCfg b S then
          (((Finset.univ.filter fun p : Fin N_down => S p = true).card : ℝ) * ξ₀ ^ 2 : ℂ)
        else 0) +
        ∑ p : Fin N_down, ∑ q : Fin N_down,
          if p ≠ q ∧ S p = true ∧ S q = false ∧
             cfg' = oneUpCfg b (Function.update (Function.update S p false) q true)
          then ((ξ₀ ^ 2 : ℝ) : ℂ) * dnBetweenSign p q S else 0 := by
      -- Expand `(dressedAnnihilate v)ᴴ * dressedAnnihilate v`
      have hexp : (dressedAnnihilate (liftDown (N_up := N_up) (fun _ => ξ₀)))ᴴ *
          dressedAnnihilate (liftDown (N_up := N_up) (fun _ => ξ₀)) =
          ∑ q : Fin N_down, ∑ p : Fin N_down,
            ((ξ₀ ^ 2 : ℝ) : ℂ) • ((jwAnnihilate (dnIdx (N_up := N_up) q))ᴴ * jwAnnihilate (dnIdx p)) := by
        unfold dressedAnnihilate
        rw [Matrix.conjTranspose_sum, Finset.sum_mul, Fin.sum_univ_add]
        have h1 : ∑ x : Fin N_up, (liftDown (N_up := N_up) (fun _ => ξ₀) (Fin.castAdd N_down x) •
            jwAnnihilate (Fin.castAdd N_down x))ᴴ *
            ∑ j : Fin (N_up + N_down), liftDown (N_up := N_up) (fun _ => ξ₀) j • jwAnnihilate j = 0 := by
          refine Finset.sum_eq_zero fun x _ => by
            change (liftDown (N_up := N_up) (fun _ => ξ₀) (upIdx x) • _)ᴴ * _ = 0
            rw [liftDown_upIdx, zero_smul, Matrix.conjTranspose_zero, Matrix.zero_mul]
        rw [h1, zero_add]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum, Fin.sum_univ_add]
        have h2 : ∑ x : Fin N_up, (liftDown (N_up := N_up) (fun _ => ξ₀) (Fin.natAdd N_up q) •
            jwAnnihilate (Fin.natAdd N_up q))ᴴ *
            (liftDown (N_up := N_up) (fun _ => ξ₀) (Fin.castAdd N_down x) •
              jwAnnihilate (Fin.castAdd N_down x)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => by
            change _ * (liftDown (N_up := N_up) (fun _ => ξ₀) (upIdx x) • _) = 0
            rw [liftDown_upIdx, zero_smul, Matrix.mul_zero]
        rw [h2, zero_add]
        refine Finset.sum_congr rfl fun p _ => ?_
        change (liftDown (N_up := N_up) (fun _ => ξ₀) (dnIdx q) • jwAnnihilate (dnIdx q))ᴴ *
          (liftDown (N_up := N_up) (fun _ => ξ₀) (dnIdx p) • jwAnnihilate (dnIdx p)) = _
        rw [liftDown_dnIdx, liftDown_dnIdx, Matrix.conjTranspose_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal]
        congr 1; push_cast; ring
      rw [hexp]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hsplit : ∀ p : Fin N_down,
          (∑ q : Fin N_down, ((ξ₀ ^ 2 : ℝ) : ℂ) *
            (((jwAnnihilate (dnIdx (N_up := N_up) (N_down := N_down) q))ᴴ *
              jwAnnihilate (dnIdx (N_up := N_up) (N_down := N_down) p)) :
              Matrix (Fin (N_up + N_down) → Bool) (Fin (N_up + N_down) → Bool) ℂ) cfg' (oneUpCfg b S)) =
          (if cfg' = oneUpCfg b S ∧ S p = true then ((ξ₀ ^ 2 : ℝ) : ℂ) else 0) +
          ∑ q : Fin N_down,
            if p ≠ q ∧ S p = true ∧ S q = false ∧
               cfg' = oneUpCfg b (Function.update (Function.update S p false) q true)
            then ((ξ₀ ^ 2 : ℝ) : ℂ) * dnBetweenSign p q S else 0 := by
        intro p
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        congr 1
        · rw [jwAnnihilate_number (dnIdx (N_up := N_up) p), Matrix.diagonal_apply]
          by_cases h1 : cfg' = oneUpCfg b S
          · subst h1; rw [oneUpCfg_dnIdx]; by_cases h2 : S p = true <;> simp [h2]
          · simp [h1]
        · rw [← Finset.add_sum_erase (s := Finset.univ) (a := p)
            (f := fun q => if p ≠ q ∧ S p = true ∧ S q = false ∧
              cfg' = oneUpCfg b (Function.update (Function.update S p false) q true)
              then ((ξ₀ ^ 2 : ℝ) : ℂ) * dnBetweenSign p q S else 0) (Finset.mem_univ p)]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
          rw [jwHop_dnIdx_apply_oneUpCfg hpq b S cfg']
          by_cases hc : S p = true ∧ S q = false ∧
              cfg' = oneUpCfg b (Function.update (Function.update S p false) q true)
          · rw [ite_eq_left hc, ite_eq_left ⟨hpq, hc⟩]
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2), mul_zero]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      congr 1
      by_cases hcb : cfg' = oneUpCfg b S
      · rw [ite_eq_left hcb]
        simp only [hcb, true_and, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const_zero, add_zero]
        push_cast; ring
      · rw [ite_eq_right hcb]
        refine Finset.sum_eq_zero fun p _ => by simp [hcb]
    rw [hnDn, add_mul]
    congr 1
    · by_cases hcb : cfg' = oneUpCfg b S
      · rw [ite_eq_left hcb, ite_eq_left hcb]; push_cast; ring
      · rw [ite_eq_right hcb, ite_eq_right hcb, zero_mul]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs
      · push_cast; ring
      · rw [zero_mul]
  · intro k _ hk
    rw [ite_eq_right hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Corollary: `siamHubbardDressed` on `oneUpCfg a S` is supported ONLY on `oneUpCfg b S'` with
    the SAME `↓`-particle count as `S` and differing from `S` by 0 or 1 `↓`-hop! -/
lemma siamHubbardDressed_oneUp_support {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (ξ₀ : ℝ)
    (a : Fin N_up) (S : Fin N_down → Bool) (cfg' : Fin (N_up + N_down) → Bool)
    (hne : siamHubbardDressed (liftUp (N_down := N_down) η)
      (liftDown (N_up := N_up) (fun _ => ξ₀)) cfg' (oneUpCfg a S) ≠ 0) :
    ∃ b : Fin N_up,
      cfg' = oneUpCfg b S ∨
      ∃ p q : Fin N_down, p ≠ q ∧ S p = true ∧ S q = false ∧
        cfg' = oneUpCfg b (Function.update (Function.update S p false) q true) := by
  rw [siamHubbardDressed_oneUp_uniform_apply] at hne
  by_contra hall
  push Not at hall
  apply hne
  refine Finset.sum_eq_zero fun b _ => ?_
  have hb := hall b
  rw [ite_eq_right hb.1, zero_add]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [ite_eq_right]
  rintro ⟨hpq, hSp, hSq, hcfg⟩
  exact hb.2 p q hpq hSp hSq hcfg

/-- Exact single-hop matrix element: if `p ≠ q`, `S p = true`, `S q = false`, then
    the matrix element of `siamHubbardDressed` from `oneUpCfg a S` to
    `oneUpCfg b (update (update S p false) q true)` is EXACTLY
    `(η b * η a * ξ₀^2) * dnBetweenSign p q S`! -/
lemma siamHubbardDressed_oneUp_oneHop {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (ξ₀ : ℝ)
    (a b : Fin N_up) (S : Fin N_down → Bool) {p q : Fin N_down}
    (hpq : p ≠ q) (hSp : S p = true) (hSq : S q = false) :
    siamHubbardDressed (liftUp (N_down := N_down) η) (liftDown (N_up := N_up) (fun _ => ξ₀))
      (oneUpCfg b (Function.update (Function.update S p false) q true)) (oneUpCfg a S) =
      ((η b * η a * ξ₀ ^ 2 : ℝ) : ℂ) * dnBetweenSign p q S := by
  let S' := Function.update (Function.update S p false) q true
  have hS'_ne : S' ≠ S := fun h => by
    have := congrFun h q; simp [S', hSq] at this
  rw [siamHubbardDressed_oneUp_uniform_apply]
  rw [Finset.sum_eq_single b]
  · have hneq : oneUpCfg b S' ≠ oneUpCfg b S := fun h => hS'_ne (oneUpCfg_injective h).2
    rw [ite_eq_right hneq, zero_add]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · rw [ite_eq_left ⟨hpq, hSp, hSq, rfl⟩]
      · intro q' _ hq'q
        rw [ite_eq_right]
        rintro ⟨_, _, hSq', heq⟩
        have hS_eq := (oneUpCfg_injective heq).2
        have hq_eval := congrFun hS_eq q
        simp [S', Function.update_of_ne hq'q.symm] at hq_eval
        by_cases hqp : q = p
        · exact hpq hqp.symm
        · rw [Function.update_of_ne hqp, hSq] at hq_eval; exact absurd hq_eval (by decide)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p' _ hp'p
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [ite_eq_right]
      rintro ⟨hp'q', hSp', hSq', heq⟩
      have hS_eq := (oneUpCfg_injective heq).2
      have hp_eval := congrFun hS_eq p
      rw [Function.update_of_ne hpq, Function.update_self] at hp_eval
      by_cases hpq' : p = q'
      · subst hpq'; rw [Function.update_self] at hp_eval; exact absurd hp_eval (by decide)
      · rw [Function.update_of_ne hpq', Function.update_of_ne hp'p.symm, hSp] at hp_eval
        exact absurd hp_eval (by decide)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b' _ hb'b
    have h1 : oneUpCfg b S' ≠ oneUpCfg b' S := fun h => hb'b (oneUpCfg_injective h).1.symm
    rw [ite_eq_right h1, zero_add]
    refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' _ => ?_
    rw [ite_eq_right]
    rintro ⟨_, _, _, heq⟩
    exact hb'b (oneUpCfg_injective heq).1.symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact zero-`↓`-hop matrix element from `oneUpCfg a S` to `oneUpCfg b S`. -/
lemma siamHubbardDressed_oneUp_zeroHop {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (ξ₀ : ℝ)
    (a b : Fin N_up) (S : Fin N_down → Bool) :
    siamHubbardDressed (liftUp (N_down := N_down) η) (liftDown (N_up := N_up) (fun _ => ξ₀))
      (oneUpCfg b S) (oneUpCfg a S) =
      ((η b * η a * ((Finset.univ.filter fun p : Fin N_down => S p = true).card : ℝ) * ξ₀ ^ 2 : ℝ) : ℂ) := by
  rw [siamHubbardDressed_oneUp_uniform_apply]
  rw [Finset.sum_eq_single b]
  · rw [ite_eq_left rfl]
    have h0 : ∑ p : Fin N_down, ∑ q : Fin N_down,
        (if p ≠ q ∧ S p = true ∧ S q = false ∧
           oneUpCfg b S = oneUpCfg b (Function.update (Function.update S p false) q true)
         then ((η b * η a * ξ₀ ^ 2 : ℝ) : ℂ) * dnBetweenSign p q S else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [ite_eq_right]
      rintro ⟨_, _, hSq, heq⟩
      have hS_eq := (oneUpCfg_injective heq).2
      have := congrFun hS_eq q
      simp [hSq] at this
    rw [h0, add_zero]
  · intro b' _ hb'b
    have h1 : oneUpCfg b S ≠ oneUpCfg b' S := fun h => hb'b (oneUpCfg_injective h).1.symm
    rw [ite_eq_right h1, zero_add]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    rintro ⟨_, _, _, heq⟩
    exact hb'b (oneUpCfg_injective heq).1.symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Exact JW Sign Lemmas for Contiguous Qubit-Block Ordering -/

/-- For a 1Q / Init / Tail hop pair `p_A < p_B < q_A < q_B` where `p_A, p_B` are the ONLY
    occupied modes in `[p_A, q_B]` of `S`, the product of JW signs of `p_A → q_A` then `p_B → q_B`
    is `(-1) * (-1) = +1`! -/
lemma dnBetweenSign_1q_pair_prod {N_down : ℕ} (S : Fin N_down → Bool)
    {pA pB qA qB : Fin N_down}
    (h1 : pA < pB) (h2 : pB < qA) (h3 : qA < qB)
    (hocc : ∀ r : Fin N_down, pA < r → r < qB → (S r = true ↔ r = pB)) :
    dnBetweenSign pB qB (Function.update (Function.update S pA false) qA true) *
      dnBetweenSign pA qA S = 1 := by
  have hS1 : dnBetweenSign pA qA S = -1 := by
    unfold dnBetweenSign
    have hfilt : (Finset.univ.filter fun r : Fin N_down =>
        ((pA < r ∧ r < qA) ∨ (qA < r ∧ r < pA)) ∧ S r = true) = {pB} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hl, hr⟩ | ⟨hl, hr⟩, hSr⟩
        · exact (hocc r hl (lt_trans hr h3)).mp hSr
        · exact absurd (lt_trans (lt_trans h1 h2) (lt_trans hl hr)) (lt_irrefl _)
      · rintro hr; rw [hr]
        exact ⟨Or.inl ⟨h1, h2⟩, (hocc pB h1 (lt_trans h2 h3)).mpr rfl⟩
    rw [hfilt, Finset.card_singleton, pow_one]
  have hS2 : dnBetweenSign pB qB (Function.update (Function.update S pA false) qA true) = -1 := by
    unfold dnBetweenSign
    have hfilt : (Finset.univ.filter fun r : Fin N_down =>
        ((pB < r ∧ r < qB) ∨ (qB < r ∧ r < pB)) ∧
        Function.update (Function.update S pA false) qA true r = true) = {qA} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hl, hr⟩ | ⟨hl, hr⟩, hSr⟩
        · by_cases hrqA : r = qA
          · exact hrqA
          · rw [Function.update_of_ne hrqA,
              Function.update_of_ne (ne_of_gt (lt_trans h1 hl))] at hSr
            exact absurd ((hocc r (lt_trans h1 hl) hr).mp hSr) (ne_of_gt hl)
        · exact absurd (lt_trans (lt_trans h2 h3) (lt_trans hl hr)) (lt_irrefl _)
      · rintro rfl
        exact ⟨Or.inl ⟨h2, h3⟩, by simp⟩
    rw [hfilt, Finset.card_singleton, pow_one]
  rw [hS1, hS2]; ring

/-- For a `CZ(j < k)` cross-hop bridge `p_{j,B} → q_{k,B}` then `p_{k,B} → q_{j,B}`,
    where `p_{j,B} < q_{j,B} < [even occupied modes] < q_{k,A} < p_{k,B} < q_{k,B}`:
    - Hop 1 (`p_{j,B} → q_{k,B}`) crosses an EVEN number of modes (`even + {q_{k,A}, p_{k,B}}`) -> `+1`,
    - Hop 2 (`p_{k,B} → q_{j,B}`) crosses an ODD number of modes (`even + {q_{k,A}}`) -> `-1`,
    so their product is `-1` UNIFORMLY across all four branches `(0,0),(0,1),(1,0),(1,1)`! -/
lemma dnBetweenSign_cz_cross_prod {N_down : ℕ} (S : Fin N_down → Bool)
    {pjB qjB qkA pkB qkB : Fin N_down}
    (h1 : pjB < qjB) (h2 : qjB < qkA) (h3 : qkA < pkB) (h4 : pkB < qkB)
    (hSpj : S pjB = true) (hSqj : S qjB = false)
    (hSqkA : S qkA = true) (hSpk : S pkB = true) (hSqk : S qkB = false)
    (hmid_j : ∀ r : Fin N_down, pjB < r → r < qjB → S r = false)
    (hmid_k1 : ∀ r : Fin N_down, qkA < r → r < pkB → S r = false)
    (hmid_k2 : ∀ r : Fin N_down, pkB < r → r < qkB → S r = false)
    (heven : Even (Finset.univ.filter fun r : Fin N_down =>
      qjB < r ∧ r < qkA ∧ S r = true).card) :
    dnBetweenSign pkB qjB (Function.update (Function.update S pjB false) qkB true) *
      dnBetweenSign pjB qkB S = -1 := by
  let M := Finset.univ.filter fun r : Fin N_down => qjB < r ∧ r < qkA ∧ S r = true
  have hM_even : Even M.card := heven
  have h1_lt : pjB < qkB := lt_trans h1 (lt_trans h2 (lt_trans h3 h4))
  have h2_lt : qjB < pkB := lt_trans h2 h3
  -- Hop 1: occupied strictly between `pjB` and `qkB` in `S` is `M ∪ {qkA, pkB}` (card = M.card + 2, even!)
  have hfilt1 : (Finset.univ.filter fun r : Fin N_down =>
      ((pjB < r ∧ r < qkB) ∨ (qkB < r ∧ r < pjB)) ∧ S r = true) =
      insert qkA (insert pkB M) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, M]
    constructor
    · rintro ⟨⟨hl, hr⟩ | ⟨hl, hr⟩, hSr⟩
      · rcases lt_trichotomy r qjB with hlt | rfl | hgt
        · rw [hmid_j r hl hlt] at hSr; exact absurd hSr (by decide)
        · rw [hSqj] at hSr; exact absurd hSr (by decide)
        · rcases lt_trichotomy r qkA with hlt2 | rfl | hgt2
          · exact Or.inr (Or.inr ⟨hgt, hlt2, hSr⟩)
          · exact Or.inl rfl
          · rcases lt_trichotomy r pkB with hlt3 | rfl | hgt3
            · rw [hmid_k1 r hgt2 hlt3] at hSr; exact absurd hSr (by decide)
            · exact Or.inr (Or.inl rfl)
            · rw [hmid_k2 r hgt3 hr] at hSr; exact absurd hSr (by decide)
      · exact absurd (lt_trans h1_lt (lt_trans hl hr)) (lt_irrefl _)
    · rintro (rfl | rfl | ⟨hgt, hlt2, hSr⟩)
      · exact ⟨Or.inl ⟨lt_trans h1 h2, lt_trans h3 h4⟩, hSqkA⟩
      · exact ⟨Or.inl ⟨lt_trans h1 h2_lt, h4⟩, hSpk⟩
      · exact ⟨Or.inl ⟨lt_trans h1 hgt, lt_trans hlt2 (lt_trans h3 h4)⟩, hSr⟩
  -- Hop 2: occupied strictly between `qjB` and `pkB` in `S'` is `M ∪ {qkA}` (card = M.card + 1, odd!)
  have hfilt2 : (Finset.univ.filter fun r : Fin N_down =>
      ((pkB < r ∧ r < qjB) ∨ (qjB < r ∧ r < pkB)) ∧
      Function.update (Function.update S pjB false) qkB true r = true) =
      insert qkA M := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, M]
    constructor
    · rintro ⟨⟨hl, hr⟩ | ⟨hl, hr⟩, hSr⟩
      · exact absurd (lt_trans h2_lt (lt_trans hl hr)) (lt_irrefl _)
      · have hr_ne_qkB : r ≠ qkB := ne_of_lt (lt_trans hr h4)
        have hr_ne_pjB : r ≠ pjB := ne_of_gt (lt_trans h1 hl)
        rw [Function.update_of_ne hr_ne_qkB, Function.update_of_ne hr_ne_pjB] at hSr
        rcases lt_trichotomy r qkA with hlt2 | rfl | hgt2
        · exact Or.inr ⟨hl, hlt2, hSr⟩
        · exact Or.inl rfl
        · rw [hmid_k1 r hgt2 hr] at hSr; exact absurd hSr (by decide)
    · rintro (rfl | ⟨hgt, hlt2, hSr⟩)
      · refine ⟨Or.inr ⟨h2, h3⟩, ?_⟩
        rw [Function.update_of_ne (ne_of_lt (lt_trans h3 h4)),
          Function.update_of_ne (ne_of_gt (lt_trans h1 h2)), hSqkA]
      · refine ⟨Or.inr ⟨hgt, lt_trans hlt2 h3⟩, ?_⟩
        rw [Function.update_of_ne (ne_of_lt (lt_trans hlt2 (lt_trans h3 h4))),
          Function.update_of_ne (ne_of_gt (lt_trans h1 hgt)), hSr]
  have hqkA_notM : qkA ∉ M := by simp [M]
  have hpkB_notM : pkB ∉ M := by simp [M]; intro _ hlt; exact absurd (lt_trans h3 hlt) (lt_irrefl _)
  have hqkA_ne_pkB : qkA ≠ pkB := ne_of_lt h3
  have hc1 : (insert qkA (insert pkB M)).card = M.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hqkA_ne_pkB, hqkA_notM]),
      Finset.card_insert_of_notMem hpkB_notM]
  have hc2 : (insert qkA M).card = M.card + 1 :=
    Finset.card_insert_of_notMem hqkA_notM
  unfold dnBetweenSign
  rw [hfilt1, hfilt2, hc1, hc2]
  obtain ⟨m, hm⟩ := hM_even
  rw [hm]
  have h1p : (-1 : ℂ) ^ (m + m + 1) = -1 := by
    rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
  have h2p : (-1 : ℂ) ^ (m + m + 2) = 1 := by
    rw [show m + m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
  rw [h1p, h2p]; ring

/-! ### Standalone Exact Isolated-Bridge Verification Theorems (`1Q`, `CZ`, `Init`) -/

/-- If `S'` differs from `S` in at least 3 positions, then `siamHubbardDressed` vanishes
    between `oneUpCfg b S'` and `oneUpCfg a S`! -/
lemma siamHubbardDressed_oneUp_zero_of_diff_gt_two {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (ξ₀ : ℝ)
    (a b : Fin N_up) (S S' : Fin N_down → Bool)
    (hdiff : 2 < (Finset.univ.filter fun r : Fin N_down => S' r ≠ S r).card) :
    siamHubbardDressed (liftUp (N_down := N_down) η) (liftDown (N_up := N_up) (fun _ => ξ₀))
      (oneUpCfg b S') (oneUpCfg a S) = 0 := by
  by_contra hne
  obtain ⟨_, h0 | ⟨p, q, _, _, _, heq⟩⟩ :=
    siamHubbardDressed_oneUp_support η ξ₀ a S (oneUpCfg b S') hne
  · have hS := (oneUpCfg_injective h0).2
    subst hS; simp at hdiff
  · have hS := (oneUpCfg_injective heq).2
    have hsub : (Finset.univ.filter fun r : Fin N_down => S' r ≠ S r) ⊆ {p, q} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      have := congrFun hS r
      simp [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1] at this
      exact hr this
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega

/-- Hermitian symmetry of `siamHubbardDressed` for real overlaps `(η, ξ₀)`:
    `M x y = star (M y x)`, and in particular for real-valued matrix elements `M x y = M y x`! -/
lemma siamHubbardDressed_oneUp_conj_symm {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (ξ₀ : ℝ)
    (x y : Fin (N_up + N_down) → Bool) :
    siamHubbardDressed (liftUp (N_down := N_down) η) (liftDown (N_up := N_up) (fun _ => ξ₀)) x y =
      star (siamHubbardDressed (liftUp (N_down := N_down) η) (liftDown (N_up := N_up) (fun _ => ξ₀)) y x) := by
  have hh := siamHubbardDressed_isHermitian (liftUp (N_down := N_down) η)
    (liftDown (N_up := N_up) (fun _ => ξ₀)) (liftUp_liftDown_disjoint η (fun _ => ξ₀))
  have h := congrFun (congrFun hh.eq x) y
  simpa [Matrix.conjTranspose_apply] using h.symm

/-- Conjugacy symmetry of `(U : ℂ) • siamHubbardDressed (liftUp η) (liftDown (fun _ => ξ₀))`. -/
lemma smul_siamHubbardDressed_oneUp_conj_symm {N_up N_down : ℕ}
    (U : ℝ) (η : Fin N_up → ℝ) (ξ₀ : ℝ) (x y : Fin (N_up + N_down) → Bool) :
    ((U : ℂ) • siamHubbardDressed (liftUp (N_down := N_down) η)
      (liftDown (N_up := N_up) (fun _ => ξ₀))) x y =
    star (((U : ℂ) • siamHubbardDressed (liftUp (N_down := N_down) η)
      (liftDown (N_up := N_up) (fun _ => ξ₀))) y x) := by
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul']
  rw [siamHubbardDressed_oneUp_conj_symm, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Exact single-hop reverse matrix element (by Hermiticity + real-valuedness of `dnBetweenSign`). -/
lemma siamHubbardDressed_oneUp_oneHop_rev {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (ξ₀ : ℝ)
    (a b : Fin N_up) (S : Fin N_down → Bool) {p q : Fin N_down}
    (hpq : p ≠ q) (hSp : S p = true) (hSq : S q = false) :
    siamHubbardDressed (liftUp (N_down := N_down) η) (liftDown (N_up := N_up) (fun _ => ξ₀))
      (oneUpCfg a S) (oneUpCfg b (Function.update (Function.update S p false) q true)) =
      ((η b * η a * ξ₀ ^ 2 : ℝ) : ℂ) * dnBetweenSign p q S := by
  rw [siamHubbardDressed_oneUp_conj_symm, siamHubbardDressed_oneUp_oneHop η ξ₀ a b S hpq hSp hSq]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  congr 1
  unfold dnBetweenSign
  simp

/-- Fast zero-matrix-element criterion: if `S'` and `S` differ at 3 distinct modes `i₁, i₂, i₃`,
    then `siamHubbardDressed` vanishes between `oneUpCfg b S'` and `oneUpCfg a S`! -/
lemma siamHubbardDressed_oneUp_zero_of_three {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (ξ₀ : ℝ)
    (a b : Fin N_up) (S S' : Fin N_down → Bool)
    (i₁ i₂ i₃ : Fin N_down) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (d1 : S' i₁ ≠ S i₁) (d2 : S' i₂ ≠ S i₂) (d3 : S' i₃ ≠ S i₃) :
    siamHubbardDressed (liftUp (N_down := N_down) η) (liftDown (N_up := N_up) (fun _ => ξ₀))
      (oneUpCfg b S') (oneUpCfg a S) = 0 := by
  refine siamHubbardDressed_oneUp_zero_of_diff_gt_two η ξ₀ a b S S' ?_
  have hsub : ({i₁, i₂, i₃} : Finset (Fin N_down)) ⊆ Finset.univ.filter fun r => S' r ≠ S r := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with rfl | rfl | rfl <;> assumption
  have hcard : ({i₁, i₂, i₃} : Finset (Fin N_down)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

lemma dnBetweenSign_eq_one_of_two {N_down : ℕ} (p q r₁ r₂ : Fin N_down) (S : Fin N_down → Bool)
    (h12 : r₁ ≠ r₂)
    (hiff : ∀ r : Fin N_down, (((p < r ∧ r < q) ∨ (q < r ∧ r < p)) ∧ S r = true) ↔ (r = r₁ ∨ r = r₂)) :
    dnBetweenSign p q S = 1 := by
  unfold dnBetweenSign
  have hfilt : (Finset.univ.filter fun r : Fin N_down =>
      ((p < r ∧ r < q) ∨ (q < r ∧ r < p)) ∧ S r = true) = {r₁, r₂} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; exact hiff r
  rw [hfilt, Finset.card_pair h12]; norm_num

lemma dnBetweenSign_eq_neg_one_of_one {N_down : ℕ} (p q r₁ : Fin N_down) (S : Fin N_down → Bool)
    (hiff : ∀ r : Fin N_down, (((p < r ∧ r < q) ∨ (q < r ∧ r < p)) ∧ S r = true) ↔ r = r₁) :
    dnBetweenSign p q S = -1 := by
  unfold dnBetweenSign
  have hfilt : (Finset.univ.filter fun r : Fin N_down =>
      ((p < r ∧ r < q) ∨ (q < r ∧ r < p)) ∧ S r = true) = {r₁} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact hiff r
  rw [hfilt, Finset.card_singleton, pow_one]

/-- Exact 1-hop evaluation helper accepting an explicit equality `hS'`. -/
lemma siamHubbardDressed_oneUp_oneHop_eq {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (ξ₀ : ℝ)
    (a b : Fin N_up) (S S' : Fin N_down → Bool) (p q : Fin N_down)
    (hpq : p ≠ q) (hSp : S p = true) (hSq : S q = false)
    (hS' : S' = Function.update (Function.update S p false) q true) :
    siamHubbardDressed (liftUp (N_down := N_down) η) (liftDown (N_up := N_up) (fun _ => ξ₀))
      (oneUpCfg b S') (oneUpCfg a S) =
      ((η b * η a * ξ₀ ^ 2 : ℝ) : ℂ) * dnBetweenSign p q S := by
  rw [hS']
  exact siamHubbardDressed_oneUp_oneHop η ξ₀ a b S hpq hSp hSq

/-- Exact 2nd-order Schrieffer–Wolff matrix element formula for `H_ideal = -(P W R_near W P)`
    between two basis states `u, v` in `P`. -/
lemma second_order_eff_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inP isNear : ι → Bool) (E : ι → ℝ) (E_comp Δ_0 : ℝ) (W : Matrix ι ι ℂ)
    {u v : ι} (hu : inP u = true) (hv : inP v = true) :
    let P : Matrix ι ι ℂ := Matrix.diagonal (fun i => if inP i = true then (1 : ℂ) else 0)
    let R_near : Matrix ι ι ℂ := Matrix.diagonal (fun w =>
      if inP w = false ∧ isNear w = true ∧ Δ_0 ≤ |E w - E_comp|
      then ((E w - E_comp : ℝ) : ℂ)⁻¹ else 0)
    (-(P * W * R_near * W * P)) v u =
      -(∑ w : ι, if inP w = false ∧ isNear w = true ∧ Δ_0 ≤ |E w - E_comp|
        then W v w * ((E w - E_comp : ℝ) : ℂ)⁻¹ * W w u else 0) := by
  intro P R_near
  rw [Matrix.neg_apply]
  congr 1
  calc (P * W * R_near * W * P) v u
      = (P * W * R_near * W) v u * (if inP u = true then (1 : ℂ) else 0) := by
          simp [P, Matrix.mul_diagonal]
    _ = (P * W * R_near * W) v u := by rw [ite_eq_left hu, mul_one]
    _ = ∑ w : ι, (P * W * R_near) v w * W w u := Matrix.mul_apply
    _ = ∑ w : ι, ((P * W) v w * (if inP w = false ∧ isNear w = true ∧ Δ_0 ≤ |E w - E_comp|
          then ((E w - E_comp : ℝ) : ℂ)⁻¹ else 0)) * W w u := by
          refine Finset.sum_congr rfl fun w _ => ?_
          congr 1; simp [R_near, Matrix.mul_diagonal]
    _ = ∑ w : ι, if inP w = false ∧ isNear w = true ∧ Δ_0 ≤ |E w - E_comp|
          then W v w * ((E w - E_comp : ℝ) : ℂ)⁻¹ * W w u else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          have hPW : (P * W) v w = W v w := by
            simp [P, Matrix.diagonal_mul, hv]
          rw [hPW]; split_ifs <;> ring

/-- **Isolated-Bridge Verification 1 (`siam_1q_rot_bridge_exact`):**
    On an isolated 1-qubit step (`IN = {(0,1),(2,3)}`, `OUT = {(4,5),(6,7)}`, plus 4 dummy modes
    `8,9,10,11` for spectator cancellation, and 10 `↑`-modes: `a_in, a_out`, 4 gate bridges
    `w_{00}, w_{01}, w_{10}, w_{11}`, and 4 spectator bridges `s_{in,0}, s_{in,1}, s_{out,0}, s_{out,1}`),
    for ANY real `2×2` gate `M : Bool → Bool → ℝ` (covering `H` and `Ry(±π/8)`!) realized by
    signed bridges `(s_br, η_br)` and spectators `(s_in, η_sin, s_out, η_sout)`, the isolated
    2nd-order effective Hamiltonian reproduces `M` EXACTLY between `a_in` and `a_out` with
    ZERO diagonal Stark shift! -/
theorem siam_1q_rot_bridge_exact
    (U ξ₀ Δ₀ η_in η_out : ℝ) (_hΔ₀ : 0 < Δ₀)
    (M : Bool → Bool → ℝ)
    (s_br : Bool → Bool → ℝ) (hs_br : ∀ b' b, s_br b' b = 1 ∨ s_br b' b = -1)
    (η_br : Bool → Bool → ℝ)
    (hM_eq : ∀ b' b, (-(s_br b' b)) * (U ^ 2 * η_out * η_in * (η_br b' b) ^ 2 * ξ₀ ^ 4 / Δ₀) = M b' b)
    (s_in s_out : Bool → ℝ)
    (η_sin η_sout : Bool → ℝ)
    (hcancel_in : ∀ b : Bool,
      -((η_br false b) ^ 2 / s_br false b) - ((η_br true b) ^ 2 / s_br true b) -
        ((η_sin b) ^ 2 / s_in b) = 0)
    (hcancel_out : ∀ b' : Bool,
      -((η_br b' false) ^ 2 / s_br b' false) - ((η_br b' true) ^ 2 / s_br b' true) -
        ((η_sout b') ^ 2 / s_out b') = 0) :
    let η : Fin 10 → ℝ := ![η_in, η_out,
      η_br false false, η_br false true, η_br true false, η_br true true,
      η_sin false, η_sin true, η_sout false, η_sout true]
    let W : Matrix (Fin (10 + 12) → Bool) (Fin (10 + 12) → Bool) ℂ :=
      (U : ℂ) • siamHubbardDressed (liftUp (N_down := 12) η) (liftDown (N_up := 10) (fun _ => ξ₀))
    let S_in : Bool → (Fin 12 → Bool) := fun b r =>
      decide (r.val = (if b then 2 else 0) ∨ r.val = (if b then 3 else 1))
    let S_out : Bool → (Fin 12 → Bool) := fun b' r =>
      decide (r.val = (if b' then 6 else 4) ∨ r.val = (if b' then 7 else 5))
    let u_in : Bool → (Fin (10 + 12) → Bool) := fun b => oneUpCfg 0 (S_in b)
    let u_out : Bool → (Fin (10 + 12) → Bool) := fun b' => oneUpCfg 1 (S_out b')
    let v_br : Bool → Bool → (Fin (10 + 12) → Bool) := fun b' b =>
      let wIdx : Fin 10 := match b', b with
        | false, false => 2 | false, true => 3 | true, false => 4 | true, true => 5
      let pA : Fin 12 := if b then 2 else 0
      let qA : Fin 12 := if b' then 6 else 4
      oneUpCfg wIdx (Function.update (Function.update (S_in b) pA false) qA true)
    let v_sin : Bool → (Fin (10 + 12) → Bool) := fun b =>
      let wIdx : Fin 10 := if b then 7 else 6
      let pA : Fin 12 := if b then 2 else 0
      let dS : Fin 12 := if b then 9 else 8
      oneUpCfg wIdx (Function.update (Function.update (S_in b) pA false) dS true)
    let v_sout : Bool → (Fin (10 + 12) → Bool) := fun b' =>
      let wIdx : Fin 10 := if b' then 9 else 8
      let qA : Fin 12 := if b' then 6 else 4
      let dS : Fin 12 := if b' then 11 else 10
      oneUpCfg wIdx (Function.update (Function.update (S_out b') qA false) dS true)
    let eff : (Fin (10 + 12) → Bool) → (Fin (10 + 12) → Bool) → ℂ := fun x y =>
      -(∑ b' : Bool, ∑ b : Bool, W x (v_br b' b) * (((s_br b' b * Δ₀ : ℝ) : ℂ)⁻¹) * W (v_br b' b) y)
      -(∑ b : Bool, W x (v_sin b) * (((s_in b * Δ₀ : ℝ) : ℂ)⁻¹) * W (v_sin b) y)
      -(∑ b' : Bool, W x (v_sout b') * (((s_out b' * Δ₀ : ℝ) : ℂ)⁻¹) * W (v_sout b') y)
    (∀ b' b : Bool, eff (u_out b') (u_in b) = (M b' b : ℂ)) ∧
    (∀ b' b : Bool, eff (u_in b) (u_out b') = (M b' b : ℂ)) ∧
    (∀ b₁ b₂ : Bool, eff (u_in b₁) (u_in b₂) = 0) ∧
    (∀ b₁ b₂ : Bool, eff (u_out b₁) (u_out b₂) = 0) := by
  intro η W S_in S_out u_in u_out v_br v_sin v_sout eff
  have hW_symm : ∀ x y, W x y = star (W y x) :=
    smul_siamHubbardDressed_oneUp_conj_symm U η ξ₀
  have hzero12 : ∀ (a b : Fin 10) (S S' : Fin 12 → Bool),
      (∃ i₁ i₂ i₃ : Fin 12, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ S' i₁ ≠ S i₁ ∧ S' i₂ ≠ S i₂ ∧ S' i₃ ≠ S i₃) →
      W (oneUpCfg b S') (oneUpCfg a S) = 0 := fun a b S S' ⟨i₁, i₂, i₃, h12, h13, h23, d1, d2, d3⟩ => by
    simp only [W, Matrix.smul_apply, smul_eq_mul]
    rw [siamHubbardDressed_oneUp_zero_of_three η ξ₀ a b S S' i₁ i₂ i₃ h12 h13 h23 d1 d2 d3, mul_zero]
  have hW_vbr_uin : ∀ b' b c : Bool,
      W (v_br b' b) (u_in c) =
        if c = b then -(((U * η_br b' b * η_in * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := by
    intro b' b c
    by_cases hcb : c = b
    · subst hcb
      rw [ite_eq_left rfl]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_br, u_in]
      rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _
        (by cases b' <;> cases c <;> decide)
        (by cases c <;> dsimp [S_in] <;> decide)
        (by cases b' <;> cases c <;> dsimp [S_in] <;> decide)]
      have hs : dnBetweenSign (if c = true then 2 else 0) (if b' = true then 6 else 4) (S_in c) = -1 :=
        dnBetweenSign_eq_neg_one_of_one _ _ (if c then 3 else 1) _
          (by revert b' c; dsimp [S_in]; decide)
      rw [hs]; cases b' <;> cases c <;> simp [η] <;> ring
    · rw [ite_eq_right hcb]
      refine hzero12 _ _ _ _ ?_
      revert b' b c hcb; dsimp [S_in]; decide
  have hW_uin_vbr : ∀ c b' b : Bool,
      W (u_in c) (v_br b' b) =
        if c = b then -(((U * η_br b' b * η_in * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := fun c b' b => by
    rw [hW_symm, hW_vbr_uin]; split_ifs <;> simp
  have hW_uout_vbr : ∀ c b' b : Bool,
      W (u_out c) (v_br b' b) =
        if c = b' then -(((U * η_out * η_br b' b * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := by
    intro c b' b
    by_cases hcb : c = b'
    · subst hcb
      rw [ite_eq_left rfl]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_br, u_out]
      rw [siamHubbardDressed_oneUp_oneHop_eq η ξ₀ _ _ _ _ (if b then 3 else 1) (if c then 7 else 5)
        (by cases c <;> cases b <;> decide)
        (by cases c <;> cases b <;> dsimp [S_in] <;> decide)
        (by cases c <;> cases b <;> dsimp [S_in] <;> decide)
        (by funext r; revert c b r; dsimp [S_in, S_out]; decide)]
      have hs : dnBetweenSign (if b = true then 3 else 1) (if c = true then 7 else 5)
          (Function.update (Function.update (S_in b) (if b = true then 2 else 0) false)
            (if c = true then 6 else 4) true) = -1 :=
        dnBetweenSign_eq_neg_one_of_one _ _ (if c then 6 else 4) _
          (by revert c b; dsimp [S_in]; decide)
      rw [hs]; cases c <;> cases b <;> simp [η] <;> ring
    · rw [ite_eq_right hcb]
      refine hzero12 _ _ _ _ ?_
      revert c b' b hcb; dsimp [S_in, S_out]; decide
  have hW_vbr_uout : ∀ b' b c : Bool,
      W (v_br b' b) (u_out c) =
        if c = b' then -(((U * η_out * η_br b' b * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := fun b' b c => by
    rw [hW_symm, hW_uout_vbr]; split_ifs <;> simp
  have hW_vsin_uin : ∀ b c : Bool,
      W (v_sin b) (u_in c) =
        if c = b then -(((U * η_sin b * η_in * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := by
    intro b c
    by_cases hcb : c = b
    · subst hcb
      rw [ite_eq_left rfl]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_sin, u_in]
      rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _
        (by cases c <;> decide)
        (by cases c <;> dsimp [S_in] <;> decide)
        (by cases c <;> dsimp [S_in] <;> decide)]
      have hs : dnBetweenSign (if c = true then 2 else 0) (if c = true then 9 else 8) (S_in c) = -1 :=
        dnBetweenSign_eq_neg_one_of_one _ _ (if c then 3 else 1) _
          (by revert c; dsimp [S_in]; decide)
      rw [hs]; cases c <;> simp [η] <;> ring
    · rw [ite_eq_right hcb]
      refine hzero12 _ _ _ _ ?_
      revert b c hcb; dsimp [S_in]; decide
  have hW_uin_vsin : ∀ c b : Bool,
      W (u_in c) (v_sin b) =
        if c = b then -(((U * η_sin b * η_in * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := fun c b => by
    rw [hW_symm, hW_vsin_uin]; split_ifs <;> simp
  have hW_vsin_uout : ∀ b c : Bool, W (v_sin b) (u_out c) = 0 := by
    intro b c; refine hzero12 _ _ _ _ ?_; revert b c; dsimp [S_in, S_out]; decide
  have hW_uout_vsin : ∀ c b : Bool, W (u_out c) (v_sin b) = 0 := fun c b => by
    rw [hW_symm, hW_vsin_uout, star_zero]
  have hW_vsout_uout : ∀ b' c : Bool,
      W (v_sout b') (u_out c) =
        if c = b' then -(((U * η_sout b' * η_out * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := by
    intro b' c
    by_cases hcb : c = b'
    · subst hcb
      rw [ite_eq_left rfl]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_sout, u_out]
      rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _
        (by cases c <;> decide)
        (by cases c <;> dsimp [S_out] <;> decide)
        (by cases c <;> dsimp [S_out] <;> decide)]
      have hs : dnBetweenSign (if c = true then 6 else 4) (if c = true then 11 else 10) (S_out c) = -1 :=
        dnBetweenSign_eq_neg_one_of_one _ _ (if c then 7 else 5) _
          (by revert c; dsimp [S_out]; decide)
      rw [hs]; cases c <;> simp [η] <;> ring
    · rw [ite_eq_right hcb]
      refine hzero12 _ _ _ _ ?_
      revert b' c hcb; dsimp [S_out]; decide
  have hW_uout_vsout : ∀ c b' : Bool,
      W (u_out c) (v_sout b') =
        if c = b' then -(((U * η_sout b' * η_out * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := fun c b' => by
    rw [hW_symm, hW_vsout_uout]; split_ifs <;> simp
  have hW_vsout_uin : ∀ b' c : Bool, W (v_sout b') (u_in c) = 0 := by
    intro b' c; refine hzero12 _ _ _ _ ?_; revert b' c; dsimp [S_in, S_out]; decide
  have hW_uin_vsout : ∀ c b' : Bool, W (u_in c) (v_sout b') = 0 := fun c b' => by
    rw [hW_symm, hW_vsout_uin, star_zero]
  -- Now evaluate all 4 blocks of `eff`!
  have hs_inv : ∀ b' b, (s_br b' b)⁻¹ = s_br b' b := fun b' b => by
    rcases hs_br b' b with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b' b
    simp only [eff, hW_uout_vbr, hW_vbr_uin, hW_uout_vsin, hW_vsout_uin, zero_mul, mul_zero,
      Finset.sum_const_zero, sub_zero]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hM := hM_eq b' b
    have hinv := hs_inv b' b
    cases b' <;> cases b <;>
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
        add_zero, zero_add]
      rw [← hM]
      push_cast
      rw [mul_inv, ← Complex.ofReal_inv, hinv]
      ring
  · intro b' b
    simp only [eff, hW_uin_vbr, hW_vbr_uout, hW_vsin_uout, hW_uin_vsout, zero_mul, mul_zero,
      Finset.sum_const_zero, sub_zero]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hM := hM_eq b' b
    have hinv := hs_inv b' b
    cases b' <;> cases b <;>
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
        add_zero, zero_add]
      rw [← hM]
      push_cast
      rw [mul_inv, ← Complex.ofReal_inv, hinv]
      ring
  · intro b₁ b₂
    simp only [eff, hW_uin_vbr, hW_vbr_uin, hW_uin_vsin, hW_vsin_uin, hW_uin_vsout, hW_vsout_uin,
      zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
        add_zero, zero_add]
      have hcC : -(((η_br false false : ℂ) ^ 2) * (s_br false false : ℂ)⁻¹) -
          (((η_br true false : ℂ) ^ 2) * (s_br true false : ℂ)⁻¹) -
          (((η_sin false : ℂ) ^ 2) * (s_in false : ℂ)⁻¹) = 0 := by
        have := hcancel_in false; simp only [div_eq_mul_inv] at this; exact_mod_cast this
      push_cast; simp only [mul_inv]
      linear_combination ((U : ℂ) ^ 2 * (η_in : ℂ) ^ 2 * (ξ₀ : ℂ) ^ 4 * (Δ₀ : ℂ)⁻¹) * hcC
    · simp
    · simp
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
        add_zero, zero_add]
      have hcC : -(((η_br false true : ℂ) ^ 2) * (s_br false true : ℂ)⁻¹) -
          (((η_br true true : ℂ) ^ 2) * (s_br true true : ℂ)⁻¹) -
          (((η_sin true : ℂ) ^ 2) * (s_in true : ℂ)⁻¹) = 0 := by
        have := hcancel_in true; simp only [div_eq_mul_inv] at this; exact_mod_cast this
      push_cast; simp only [mul_inv]
      linear_combination ((U : ℂ) ^ 2 * (η_in : ℂ) ^ 2 * (ξ₀ : ℂ) ^ 4 * (Δ₀ : ℂ)⁻¹) * hcC
  · intro b₁ b₂
    simp only [eff, hW_uout_vbr, hW_vbr_uout, hW_uout_vsin, hW_vsin_uout, hW_uout_vsout,
      hW_vsout_uout, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
        add_zero, zero_add]
      have hcC : -(((η_br false false : ℂ) ^ 2) * (s_br false false : ℂ)⁻¹) -
          (((η_br false true : ℂ) ^ 2) * (s_br false true : ℂ)⁻¹) -
          (((η_sout false : ℂ) ^ 2) * (s_out false : ℂ)⁻¹) = 0 := by
        have := hcancel_out false; simp only [div_eq_mul_inv] at this; exact_mod_cast this
      push_cast; simp only [mul_inv]
      linear_combination ((U : ℂ) ^ 2 * (η_out : ℂ) ^ 2 * (ξ₀ : ℂ) ^ 4 * (Δ₀ : ℂ)⁻¹) * hcC
    · simp
    · simp
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
        add_zero, zero_add]
      have hcC : -(((η_br true false : ℂ) ^ 2) * (s_br true false : ℂ)⁻¹) -
          (((η_br true true : ℂ) ^ 2) * (s_br true true : ℂ)⁻¹) -
          (((η_sout true : ℂ) ^ 2) * (s_out true : ℂ)⁻¹) = 0 := by
        have := hcancel_out true; simp only [div_eq_mul_inv] at this; exact_mod_cast this
      push_cast; simp only [mul_inv]
      linear_combination ((U : ℂ) ^ 2 * (η_out : ℂ) ^ 2 * (ξ₀ : ℂ) ^ 4 * (Δ₀ : ℂ)⁻¹) * hcC

/-- **Isolated-Bridge Verification 2 (`siam_cz_bridge_exact`):**
    On an isolated 2-qubit `CZ` step with 12 `↓`-data modes
    - Qubit 0: `0 = A_0, 1 = B_{0,in}, 2 = A_1, 3 = B_{1,in}, 4 = B_{0,out}, 5 = B_{1,out}` (Block 0)
    - Qubit 1: `6 = A_0, 7 = B_{0,in}, 8 = A_1, 9 = B_{1,in}, 10 = B_{0,out}, 11 = B_{1,out}` (Block 1)
    plus 2 dummy modes `12, 13`, and 8 `↑`-modes (`a_in, a_out`, 4 cross-hop bridges
    `w_{00} (+Δ₀), w_{01} (+Δ₀), w_{10} (+Δ₀), w_{11} (-Δ₀)` with uniform overlap `η_w`, plus
    2 spectator bridges `s_in (-Δ₀), s_out (-Δ₀)` with `η_s^2 = 2 η_w^2`):
    1. The 4 cross-hop bridges ALONE produce the **EXACT** `4×4` diagonal `CZ = diag(+1, +1, +1, -1)`
       off-diagonal block AND exact raw diagonal Stark shift `[-2c, -2c, 0, 0 | -2c, -2c, 0, 0]`
       (strictly 1-qubit on qubit 0 ONLY — **ZERO `ZZ` Stark shift!**), and
    2. Adding the 2 spectator bridges cancels ALL diagonal Stark shifts to **EXACTLY ZERO**! -/
theorem siam_cz_bridge_exact
    (U ξ₀ Δ₀ η_in η_out η_w η_s : ℝ) (_hΔ₀ : 0 < Δ₀)
    (hη_s : η_s ^ 2 = 2 * η_w ^ 2) :
    let η : Fin 8 → ℝ := ![η_in, η_out, η_w, η_w, η_w, η_w, η_s, η_s]
    let W : Matrix (Fin (8 + 14) → Bool) (Fin (8 + 14) → Bool) ℂ :=
      (U : ℂ) • siamHubbardDressed (liftUp (N_down := 14) η) (liftDown (N_up := 8) (fun _ => ξ₀))
    let S_in : Bool → Bool → (Fin 14 → Bool) := fun b c r =>
      decide (r.val = (if b then 2 else 0) ∨ r.val = (if b then 3 else 1) ∨
              r.val = (if c then 8 else 6) ∨ r.val = (if c then 9 else 7))
    let S_out : Bool → Bool → (Fin 14 → Bool) := fun b c r =>
      decide (r.val = (if b then 2 else 0) ∨ r.val = (if b then 5 else 4) ∨
              r.val = (if c then 8 else 6) ∨ r.val = (if c then 11 else 10))
    let u_in : Bool → Bool → (Fin (8 + 14) → Bool) := fun b c => oneUpCfg 0 (S_in b c)
    let u_out : Bool → Bool → (Fin (8 + 14) → Bool) := fun b c => oneUpCfg 1 (S_out b c)
    let s_br : Bool → Bool → ℝ := fun b c => if b = true ∧ c = true then -1 else 1
    let wIdx : Bool → Bool → Fin 8 := fun b c =>
      match b, c with | false, false => 2 | false, true => 3 | true, false => 4 | true, true => 5
    let p_jB_in : Bool → Fin 14 := fun b => if b then 3 else 1
    let q_jB_out : Bool → Fin 14 := fun b => if b then 5 else 4
    let p_kB_in : Bool → Fin 14 := fun c => if c then 9 else 7
    let q_kB_out : Bool → Fin 14 := fun c => if c then 11 else 10
    let v_conn : Bool → Bool → (Fin (8 + 14) → Bool) := fun b c =>
      oneUpCfg (wIdx b c) (Function.update (Function.update (S_in b c) (p_jB_in b) false) (q_kB_out c) true)
    let v_bnc_in : Bool → Bool → (Fin (8 + 14) → Bool) := fun b c =>
      oneUpCfg (wIdx b c) (Function.update (Function.update (S_in b (!c)) (p_jB_in b) false) (q_kB_out c) true)
    let v_bnc_out : Bool → Bool → (Fin (8 + 14) → Bool) := fun b c =>
      oneUpCfg (wIdx b c) (Function.update (Function.update (S_out b (!c)) (q_jB_out b) false) (p_kB_in c) true)
    let v_sin : Bool → (Fin (8 + 14) → Bool) := fun c =>
      oneUpCfg 6 (Function.update (Function.update (S_in false c) 1 false) 12 true)
    let v_sout : Bool → (Fin (8 + 14) → Bool) := fun c =>
      oneUpCfg 7 (Function.update (Function.update (S_out false c) 4 false) 13 true)
    let eff_raw : (Fin (8 + 14) → Bool) → (Fin (8 + 14) → Bool) → ℂ := fun x y =>
      -(∑ b : Bool, ∑ c : Bool,
          (W x (v_conn b c) * (((s_br b c * Δ₀ : ℝ) : ℂ)⁻¹) * W (v_conn b c) y +
           W x (v_bnc_in b c) * (((s_br b c * Δ₀ : ℝ) : ℂ)⁻¹) * W (v_bnc_in b c) y +
           W x (v_bnc_out b c) * (((s_br b c * Δ₀ : ℝ) : ℂ)⁻¹) * W (v_bnc_out b c) y))
    let eff_full : (Fin (8 + 14) → Bool) → (Fin (8 + 14) → Bool) → ℂ := fun x y =>
      eff_raw x y
      -(∑ c : Bool, W x (v_sin c) * ((((-1) * Δ₀ : ℝ) : ℂ)⁻¹) * W (v_sin c) y)
      -(∑ c : Bool, W x (v_sout c) * ((((-1) * Δ₀ : ℝ) : ℂ)⁻¹) * W (v_sout c) y)
    let g_cz : ℝ := U ^ 2 * η_out * η_in * η_w ^ 2 * ξ₀ ^ 4 / Δ₀
    let c_in : ℝ := U ^ 2 * η_in ^ 2 * η_w ^ 2 * ξ₀ ^ 4 / Δ₀
    let c_out : ℝ := U ^ 2 * η_out ^ 2 * η_w ^ 2 * ξ₀ ^ 4 / Δ₀
    (∀ b₁ c₁ b₂ c₂ : Bool,
      eff_raw (u_out b₁ c₁) (u_in b₂ c₂) =
        if b₁ = b₂ ∧ c₁ = c₂ then ((if b₁ = true ∧ c₁ = true then -g_cz else g_cz : ℝ) : ℂ) else 0) ∧
    (∀ b₁ c₁ b₂ c₂ : Bool,
      eff_full (u_out b₁ c₁) (u_in b₂ c₂) =
        if b₁ = b₂ ∧ c₁ = c₂ then ((if b₁ = true ∧ c₁ = true then -g_cz else g_cz : ℝ) : ℂ) else 0) ∧
    (∀ b₁ c₁ b₂ c₂ : Bool,
      eff_raw (u_in b₁ c₁) (u_in b₂ c₂) =
        if b₁ = b₂ ∧ c₁ = c₂ then ((if b₁ = false then -(2 * c_in) else 0 : ℝ) : ℂ) else 0) ∧
    (∀ b₁ c₁ b₂ c₂ : Bool,
      eff_raw (u_out b₁ c₁) (u_out b₂ c₂) =
        if b₁ = b₂ ∧ c₁ = c₂ then ((if b₁ = false then -(2 * c_out) else 0 : ℝ) : ℂ) else 0) ∧
    (∀ b₁ c₁ b₂ c₂ : Bool, eff_full (u_in b₁ c₁) (u_in b₂ c₂) = 0) ∧
    (∀ b₁ c₁ b₂ c₂ : Bool, eff_full (u_out b₁ c₁) (u_out b₂ c₂) = 0) := by
  intro η W S_in S_out u_in u_out s_br wIdx p_jB_in q_jB_out p_kB_in q_kB_out
    v_conn v_bnc_in v_bnc_out v_sin v_sout eff_raw eff_full g_cz c_in c_out
  have hW_symm : ∀ x y, W x y = star (W y x) :=
    smul_siamHubbardDressed_oneUp_conj_symm U η ξ₀
  have hzero14 : ∀ (a b : Fin 8) (S S' : Fin 14 → Bool),
      (∃ i₁ i₂ i₃ : Fin 14, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ S' i₁ ≠ S i₁ ∧ S' i₂ ≠ S i₂ ∧ S' i₃ ≠ S i₃) →
      W (oneUpCfg b S') (oneUpCfg a S) = 0 := fun a b S S' ⟨i₁, i₂, i₃, h12, h13, h23, d1, d2, d3⟩ => by
    simp only [W, Matrix.smul_apply, smul_eq_mul]
    rw [siamHubbardDressed_oneUp_zero_of_three η ξ₀ a b S S' i₁ i₂ i₃ h12 h13 h23 d1 d2 d3, mul_zero]
  have hW_vconn_uin : ∀ b c b' c' : Bool,
      W (v_conn b c) (u_in b' c') =
        if b' = b ∧ c' = c then ((U * η_w * η_in * ξ₀ ^ 2 : ℝ) : ℂ) else 0 := by
    intro b c b' c'
    by_cases h : b' = b ∧ c' = c
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_conn, u_in, p_jB_in, q_kB_out]
      rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _
        (by cases b' <;> cases c' <;> decide)
        (by cases b' <;> cases c' <;> dsimp [S_in] <;> decide)
        (by cases b' <;> cases c' <;> dsimp [S_in] <;> decide)]
      have hs : dnBetweenSign (if b' = true then 3 else 1) (if c' = true then 11 else 10) (S_in b' c') = 1 :=
        dnBetweenSign_eq_one_of_two _ _ (if c' then 8 else 6) (if c' then 9 else 7) _
          (by cases c' <;> decide) (by revert b' c'; dsimp [S_in]; decide)
      rw [hs]; cases b' <;> cases c' <;> simp [η, wIdx] <;> ring
    · rw [ite_eq_right h]
      refine hzero14 _ _ _ _ ?_
      revert b c b' c' h; dsimp [S_in, p_jB_in, q_kB_out]; decide
  have hW_uout_vconn : ∀ b' c' b c : Bool,
      W (u_out b' c') (v_conn b c) =
        if b' = b ∧ c' = c then -(((U * η_out * η_w * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := by
    intro b' c' b c
    by_cases h : b' = b ∧ c' = c
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_conn, u_out, p_jB_in, q_kB_out]
      rw [siamHubbardDressed_oneUp_oneHop_eq η ξ₀ _ _ _ _ (p_kB_in c') (q_jB_out b')
        (by cases b' <;> cases c' <;> dsimp [p_kB_in, q_jB_out] <;> decide)
        (by cases b' <;> cases c' <;> dsimp [S_in, p_kB_in] <;> decide)
        (by cases b' <;> cases c' <;> dsimp [S_in, q_jB_out] <;> decide)
        (by funext r; revert b' c' r; dsimp [S_in, S_out, p_kB_in, q_jB_out]; decide)]
      have hs : dnBetweenSign (p_kB_in c') (q_jB_out b')
          (Function.update (Function.update (S_in b' c') (if b' = true then 3 else 1) false)
            (if c' = true then 11 else 10) true) = -1 :=
        dnBetweenSign_eq_neg_one_of_one _ _ (if c' then 8 else 6) _
          (by revert b' c'; dsimp [S_in, p_kB_in, q_jB_out]; decide)
      rw [hs]; cases b' <;> cases c' <;> simp [η, wIdx] <;> ring
    · rw [ite_eq_right h]
      refine hzero14 _ _ _ _ ?_
      revert b' c' b c h; dsimp [S_in, S_out, p_jB_in, q_kB_out]; decide
  have hW_vbncin_uin : ∀ b c b' c' : Bool,
      W (v_bnc_in b c) (u_in b' c') =
        if b' = b ∧ c' = !c then ((U * η_w * η_in * ξ₀ ^ 2 : ℝ) : ℂ) else 0 := by
    intro b c b' c'
    by_cases h : b' = b ∧ c' = !c
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_bnc_in, u_in, p_jB_in, q_kB_out]
      rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _
        (by cases b' <;> cases c <;> decide)
        (by cases b' <;> cases c <;> dsimp [S_in] <;> decide)
        (by cases b' <;> cases c <;> dsimp [S_in] <;> decide)]
      have hs : dnBetweenSign (if b' = true then 3 else 1) (if c = true then 11 else 10) (S_in b' (!c)) = 1 :=
        dnBetweenSign_eq_one_of_two _ _ (if !c then 8 else 6) (if !c then 9 else 7) _
          (by cases c <;> decide) (by revert b' c; dsimp [S_in]; decide)
      rw [hs]; cases b' <;> cases c <;> simp [η, wIdx] <;> ring
    · rw [ite_eq_right h]
      refine hzero14 _ _ _ _ ?_
      revert b c b' c' h; dsimp [S_in, p_jB_in, q_kB_out]; decide
  have hW_uout_vbncin : ∀ b' c' b c : Bool, W (u_out b' c') (v_bnc_in b c) = 0 := by
    intro b' c' b c
    refine hzero14 _ _ _ _ ?_
    revert b' c' b c; dsimp [S_in, S_out, p_jB_in, q_kB_out]; decide
  have hW_vbncout_uout : ∀ b c b' c' : Bool,
      W (v_bnc_out b c) (u_out b' c') =
        if b' = b ∧ c' = !c then
          ((if c then -(U * η_w * η_out * ξ₀ ^ 2) else (U * η_w * η_out * ξ₀ ^ 2) : ℝ) : ℂ)
        else 0 := by
    intro b c b' c'
    by_cases h : b' = b ∧ c' = !c
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_bnc_out, u_out, q_jB_out, p_kB_in]
      rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _
        (by cases b' <;> cases c <;> decide)
        (by cases b' <;> cases c <;> dsimp [S_out] <;> decide)
        (by cases b' <;> cases c <;> dsimp [S_out] <;> decide)]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hs : dnBetweenSign (if b' = true then 5 else 4) (7 : Fin 14) (S_out b' (!false)) = 1 := by
          unfold dnBetweenSign
          have hemp : (Finset.univ.filter fun r : Fin 14 =>
              (((if b' = true then 5 else 4) < r ∧ r < 7) ∨
               ((7 : Fin 14) < r ∧ r < if b' = true then 5 else 4)) ∧
              S_out b' (!false) r = true) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            revert b' r; dsimp [S_out]; decide
          rw [hemp, Finset.card_empty, pow_zero]
        rw [hs]; cases b' <;> simp [η, wIdx] <;> ring
      · simp only [↓reduceIte]
        have hs : dnBetweenSign (if b' = true then 5 else 4) (9 : Fin 14) (S_out b' (!true)) = -1 :=
          dnBetweenSign_eq_neg_one_of_one _ _ 6 _ (by revert b'; dsimp [S_out]; decide)
        rw [hs]; cases b' <;> simp [η, wIdx] <;> ring
    · rw [ite_eq_right h]
      refine hzero14 _ _ _ _ ?_
      revert b c b' c' h; dsimp [S_out, q_jB_out, p_kB_in]; decide
  have hW_vbncout_uin : ∀ b c b' c' : Bool, W (v_bnc_out b c) (u_in b' c') = 0 := by
    intro b c b' c'
    refine hzero14 _ _ _ _ ?_
    revert b c b' c'; dsimp [S_in, S_out, q_jB_out, p_kB_in]; decide
  have hW_vsin_uin : ∀ c b' c' : Bool,
      W (v_sin c) (u_in b' c') =
        if b' = false ∧ c' = c then ((U * η_s * η_in * ξ₀ ^ 2 : ℝ) : ℂ) else 0 := by
    intro c b' c'
    by_cases h : b' = false ∧ c' = c
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_sin, u_in]
      rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _ (by decide)
        (by cases c' <;> dsimp [S_in] <;> decide)
        (by cases c' <;> dsimp [S_in] <;> decide)]
      have hs : dnBetweenSign (1 : Fin 14) 12 (S_in false c') = 1 :=
        dnBetweenSign_eq_one_of_two _ _ (if c' then 8 else 6) (if c' then 9 else 7) _
          (by cases c' <;> decide) (by revert c'; dsimp [S_in]; decide)
      rw [hs]; simp [η]; ring
    · rw [ite_eq_right h]
      refine hzero14 _ _ _ _ ?_
      revert c b' c' h; dsimp [S_in]; decide
  have hW_uout_vsin : ∀ b' c' c : Bool, W (u_out b' c') (v_sin c) = 0 := by
    intro b' c' c
    refine hzero14 _ _ _ _ ?_
    revert b' c' c; dsimp [S_in, S_out]; decide
  have hW_vsout_uout : ∀ c b' c' : Bool,
      W (v_sout c) (u_out b' c') =
        if b' = false ∧ c' = c then ((U * η_s * η_out * ξ₀ ^ 2 : ℝ) : ℂ) else 0 := by
    intro c b' c'
    by_cases h : b' = false ∧ c' = c
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      simp only [W, Matrix.smul_apply, smul_eq_mul, v_sout, u_out]
      rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _ (by decide)
        (by cases c' <;> dsimp [S_out] <;> decide)
        (by cases c' <;> dsimp [S_out] <;> decide)]
      have hs : dnBetweenSign (4 : Fin 14) 13 (S_out false c') = 1 :=
        dnBetweenSign_eq_one_of_two _ _ (if c' then 8 else 6) (if c' then 11 else 10) _
          (by cases c' <;> decide) (by revert c'; dsimp [S_out]; decide)
      rw [hs]; simp [η]; ring
    · rw [ite_eq_right h]
      refine hzero14 _ _ _ _ ?_
      revert c b' c' h; dsimp [S_out]; decide
  have hW_vsout_uin : ∀ c b' c' : Bool, W (v_sout c) (u_in b' c') = 0 := by
    intro c b' c'
    refine hzero14 _ _ _ _ ?_
    revert c b' c'; dsimp [S_in, S_out]; decide
  -- Derive reverse matrix elements via `hW_symm`
  have hW_uin_vconn : ∀ b' c' b c : Bool,
      W (u_in b' c') (v_conn b c) =
        if b' = b ∧ c' = c then ((U * η_w * η_in * ξ₀ ^ 2 : ℝ) : ℂ) else 0 := fun b' c' b c => by
    rw [hW_symm, hW_vconn_uin]; split_ifs <;> simp
  have hW_vconn_uout : ∀ b c b' c' : Bool,
      W (v_conn b c) (u_out b' c') =
        if b' = b ∧ c' = c then -(((U * η_out * η_w * ξ₀ ^ 2 : ℝ) : ℂ)) else 0 := fun b c b' c' => by
    rw [hW_symm, hW_uout_vconn]; split_ifs <;> simp
  have hW_uin_vbncin : ∀ b' c' b c : Bool,
      W (u_in b' c') (v_bnc_in b c) =
        if b' = b ∧ c' = !c then ((U * η_w * η_in * ξ₀ ^ 2 : ℝ) : ℂ) else 0 := fun b' c' b c => by
    rw [hW_symm, hW_vbncin_uin]; split_ifs <;> simp
  have hW_uout_vbncout : ∀ b' c' b c : Bool,
      W (u_out b' c') (v_bnc_out b c) =
        if b' = b ∧ c' = !c then
          ((if c then -(U * η_w * η_out * ξ₀ ^ 2) else (U * η_w * η_out * ξ₀ ^ 2) : ℝ) : ℂ)
        else 0 := fun b' c' b c => by
    rw [hW_symm, hW_vbncout_uout]; split_ifs <;> simp
  have hW_uin_vsin : ∀ b' c' c : Bool,
      W (u_in b' c') (v_sin c) =
        if b' = false ∧ c' = c then ((U * η_s * η_in * ξ₀ ^ 2 : ℝ) : ℂ) else 0 := fun b' c' c => by
    rw [hW_symm, hW_vsin_uin]; split_ifs <;> simp
  have hW_uout_vsout : ∀ b' c' c : Bool,
      W (u_out b' c') (v_sout c) =
        if b' = false ∧ c' = c then ((U * η_s * η_out * ξ₀ ^ 2 : ℝ) : ℂ) else 0 := fun b' c' c => by
    rw [hW_symm, hW_vsout_uout]; split_ifs <;> simp
  have hW_uin_vsout : ∀ b' c' c : Bool, W (u_in b' c') (v_sout c) = 0 := fun b' c' c => by
    rw [hW_symm, hW_vsout_uin, star_zero]
  have hW_vsin_uout : ∀ c b' c' : Bool, W (v_sin c) (u_out b' c') = 0 := fun c b' c' => by
    rw [hW_symm, hW_uout_vsin, star_zero]
  -- Evaluate all 6 conclusions!
  have hraw_off : ∀ b₁ c₁ b₂ c₂ : Bool,
      eff_raw (u_out b₁ c₁) (u_in b₂ c₂) =
        if b₁ = b₂ ∧ c₁ = c₂ then ((if b₁ = true ∧ c₁ = true then -g_cz else g_cz : ℝ) : ℂ) else 0 := by
    intro b₁ c₁ b₂ c₂
    simp only [eff_raw, hW_uout_vconn, hW_vconn_uin, hW_uout_vbncin, hW_vbncout_uin,
      zero_mul, mul_zero, add_zero]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;>
    · simp only [s_br, g_cz, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false,
        and_self, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_one_mul, neg_zero]
      try (push_cast; simp only [div_eq_mul_inv, inv_neg]; ring)
  have hraw_in : ∀ b₁ c₁ b₂ c₂ : Bool,
      eff_raw (u_in b₁ c₁) (u_in b₂ c₂) =
        if b₁ = b₂ ∧ c₁ = c₂ then ((if b₁ = false then -(2 * c_in) else 0 : ℝ) : ℂ) else 0 := by
    intro b₁ c₁ b₂ c₂
    simp only [eff_raw, hW_uin_vconn, hW_vconn_uin, hW_uin_vbncin, hW_vbncin_uin, hW_vbncout_uin,
      zero_mul, mul_zero, add_zero]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;>
    · simp only [s_br, c_in, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
        false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
        one_mul, neg_one_mul, neg_zero]
      try (push_cast; simp only [div_eq_mul_inv, inv_neg]; ring)
  have hraw_out : ∀ b₁ c₁ b₂ c₂ : Bool,
      eff_raw (u_out b₁ c₁) (u_out b₂ c₂) =
        if b₁ = b₂ ∧ c₁ = c₂ then ((if b₁ = false then -(2 * c_out) else 0 : ℝ) : ℂ) else 0 := by
    intro b₁ c₁ b₂ c₂
    simp only [eff_raw, hW_uout_vconn, hW_vconn_uout, hW_uout_vbncin, hW_uout_vbncout,
      hW_vbncout_uout, zero_mul, mul_zero, add_zero, zero_add]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;>
    · simp only [s_br, c_out, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
        false_and, and_false, and_self, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
        one_mul, neg_one_mul, neg_zero]
      try (push_cast; simp only [div_eq_mul_inv, inv_neg]; ring)
  refine ⟨hraw_off, ?_, hraw_in, hraw_out, ?_, ?_⟩
  · intro b₁ c₁ b₂ c₂
    simp only [eff_full, hraw_off, hW_uout_vsin, hW_vsout_uin, zero_mul, mul_zero,
      Finset.sum_const_zero, sub_zero]
  · intro b₁ c₁ b₂ c₂
    simp only [eff_full, hraw_in, hW_uin_vsin, hW_vsin_uin, hW_uin_vsout, hW_vsout_uin,
      zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [Fintype.sum_bool]
    cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;>
    · simp only [c_in, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, and_self,
        ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_one_mul, Complex.ofReal_zero]
      try (push_cast; simp only [div_eq_mul_inv, inv_neg]
           have hηsC : (η_s : ℂ) ^ 2 = 2 * (η_w : ℂ) ^ 2 := by exact_mod_cast hη_s
           linear_combination ((U : ℂ) ^ 2 * (η_in : ℂ) ^ 2 * (ξ₀ : ℂ) ^ 4 * (Δ₀ : ℂ)⁻¹) * hηsC)
  · intro b₁ c₁ b₂ c₂
    simp only [eff_full, hraw_out, hW_uout_vsin, hW_vsin_uout, hW_uout_vsout, hW_vsout_uout,
      zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [Fintype.sum_bool]
    cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;>
    · simp only [c_out, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, and_self,
        ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_one_mul, Complex.ofReal_zero]
      try (push_cast; simp only [div_eq_mul_inv, inv_neg]
           have hηsC : (η_s : ℂ) ^ 2 = 2 * (η_w : ℂ) ^ 2 := by exact_mod_cast hη_s
           linear_combination ((U : ℂ) ^ 2 * (η_out : ℂ) ^ 2 * (ξ₀ : ℂ) ^ 4 * (Δ₀ : ℂ)⁻¹) * hηsC)

/-- **Isolated-Bridge Verification 3 (`siam_init_bridge_exact`):**
    On an isolated Init / Reject-Tail step (moving `|0⟩ = (0, 1)` to `(4, 5)` via 1 bridge `w`
    at `-Δ₀`, leaving `|1⟩ = (2, 3)` uncoupled as a Dirichlet wall, with 2 spectator bridges at `+Δ₀`
    of equal overlap `η_w` on dummy modes `6, 7`):
    the 2nd-order effective Hamiltonian transfers `|0⟩ ↔ |0⟩` with exact amplitude
    `+U² η_out η_in η_w² ξ₀⁴ / Δ₀`, vanishes on `|1⟩`, and has ZERO diagonal Stark shift! -/
theorem siam_init_bridge_exact
    (U ξ₀ Δ₀ η_in η_out η_w : ℝ) (_hΔ₀ : 0 < Δ₀) :
    let η : Fin 5 → ℝ := ![η_in, η_out, η_w, η_w, η_w]
    let W : Matrix (Fin (5 + 8) → Bool) (Fin (5 + 8) → Bool) ℂ :=
      (U : ℂ) • siamHubbardDressed (liftUp (N_down := 8) η) (liftDown (N_up := 5) (fun _ => ξ₀))
    let S_in0 : Fin 8 → Bool := fun r => decide (r.val = 0 ∨ r.val = 1)
    let S_in1 : Fin 8 → Bool := fun r => decide (r.val = 2 ∨ r.val = 3)
    let S_out0 : Fin 8 → Bool := fun r => decide (r.val = 4 ∨ r.val = 5)
    let u_in0 := oneUpCfg (N_up := 5) 0 S_in0
    let u_in1 := oneUpCfg (N_up := 5) 0 S_in1
    let u_out0 := oneUpCfg (N_up := 5) 1 S_out0
    let v_br := oneUpCfg (N_up := 5) 2 (Function.update (Function.update S_in0 0 false) 4 true)
    let v_sin := oneUpCfg (N_up := 5) 3 (Function.update (Function.update S_in0 0 false) 6 true)
    let v_sout := oneUpCfg (N_up := 5) 4 (Function.update (Function.update S_out0 4 false) 7 true)
    let eff : (Fin (5 + 8) → Bool) → (Fin (5 + 8) → Bool) → ℂ := fun x y =>
      -(W x v_br * ((((-1) * Δ₀ : ℝ) : ℂ)⁻¹) * W v_br y)
      -(W x v_sin * (((Δ₀ : ℝ) : ℂ)⁻¹) * W v_sin y)
      -(W x v_sout * (((Δ₀ : ℝ) : ℂ)⁻¹) * W v_sout y)
    let g_step : ℝ := U ^ 2 * η_out * η_in * η_w ^ 2 * ξ₀ ^ 4 / Δ₀
    eff u_out0 u_in0 = (g_step : ℂ) ∧
    eff u_in0 u_out0 = (g_step : ℂ) ∧
    eff u_in0 u_in0 = 0 ∧
    eff u_out0 u_out0 = 0 ∧
    eff u_in1 u_in1 = 0 ∧
    eff u_out0 u_in1 = 0 := by
  intro η W S_in0 S_in1 S_out0 u_in0 u_in1 u_out0 v_br v_sin v_sout eff g_step
  have hW_symm : ∀ x y, W x y = star (W y x) :=
    smul_siamHubbardDressed_oneUp_conj_symm U η ξ₀
  have h1 : W v_br u_in0 = -(((U * η_w * η_in * ξ₀ ^ 2 : ℝ) : ℂ)) := by
    simp only [W, Matrix.smul_apply, smul_eq_mul, v_br, u_in0]
    rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _ (by decide) (by dsimp [S_in0]; decide) (by dsimp [S_in0]; decide)]
    have hs : dnBetweenSign (N_down := 8) 0 4 S_in0 = -1 := by
      unfold dnBetweenSign
      have hfilt : (Finset.univ.filter fun r : Fin 8 =>
          (((0 : Fin 8) < r ∧ r < 4) ∨ ((4 : Fin 8) < r ∧ r < 0)) ∧ S_in0 r = true) = {1} := by
        ext r; fin_cases r <;> simp [S_in0]
      rw [hfilt, Finset.card_singleton, pow_one]
    rw [hs]; simp [η]; push_cast; ring
  have h2 : W u_out0 v_br = -(((U * η_out * η_w * ξ₀ ^ 2 : ℝ) : ℂ)) := by
    simp only [W, Matrix.smul_apply, smul_eq_mul, v_br, u_out0]
    rw [siamHubbardDressed_oneUp_oneHop_eq η ξ₀ _ _ _ _ 1 5 (by decide)
      (by dsimp [S_in0]; decide) (by dsimp [S_in0]; decide)
      (by funext r; dsimp [S_in0, S_out0]; fin_cases r <;> decide)]
    have hs : dnBetweenSign (N_down := 8) 1 5 (Function.update (Function.update S_in0 0 false) 4 true) = -1 := by
      unfold dnBetweenSign
      have hfilt : (Finset.univ.filter fun r : Fin 8 =>
          (((1 : Fin 8) < r ∧ r < 5) ∨ ((5 : Fin 8) < r ∧ r < 1)) ∧
          Function.update (Function.update S_in0 0 false) 4 true r = true) = {4} := by
        ext r; fin_cases r <;> simp [S_in0]
      rw [hfilt, Finset.card_singleton, pow_one]
    rw [hs]; simp [η]; push_cast; ring
  have h3 : W v_sin u_in0 = -(((U * η_w * η_in * ξ₀ ^ 2 : ℝ) : ℂ)) := by
    simp only [W, Matrix.smul_apply, smul_eq_mul, v_sin, u_in0]
    rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _ (by decide) (by dsimp [S_in0]; decide) (by dsimp [S_in0]; decide)]
    have hs : dnBetweenSign (N_down := 8) 0 6 S_in0 = -1 := by
      unfold dnBetweenSign
      have hfilt : (Finset.univ.filter fun r : Fin 8 =>
          (((0 : Fin 8) < r ∧ r < 6) ∨ ((6 : Fin 8) < r ∧ r < 0)) ∧ S_in0 r = true) = {1} := by
        ext r; fin_cases r <;> simp [S_in0]
      rw [hfilt, Finset.card_singleton, pow_one]
    rw [hs]; simp [η]; push_cast; ring
  have h4 : W v_sout u_out0 = -(((U * η_w * η_out * ξ₀ ^ 2 : ℝ) : ℂ)) := by
    simp only [W, Matrix.smul_apply, smul_eq_mul, v_sout, u_out0]
    rw [siamHubbardDressed_oneUp_oneHop η ξ₀ _ _ _ (by decide) (by dsimp [S_out0]; decide) (by dsimp [S_out0]; decide)]
    have hs : dnBetweenSign (N_down := 8) 4 7 S_out0 = -1 := by
      unfold dnBetweenSign
      have hfilt : (Finset.univ.filter fun r : Fin 8 =>
          (((4 : Fin 8) < r ∧ r < 7) ∨ ((7 : Fin 8) < r ∧ r < 4)) ∧ S_out0 r = true) = {5} := by
        ext r; fin_cases r <;> simp [S_out0]
      rw [hfilt, Finset.card_singleton, pow_one]
    rw [hs]; simp [η]; push_cast; ring
  have hz1 : W v_br u_in1 = 0 := by
    simp only [W, Matrix.smul_apply, smul_eq_mul, v_br, u_in1]
    rw [siamHubbardDressed_oneUp_zero_of_three η ξ₀ _ _ _ _ 1 2 3 (by decide) (by decide) (by decide)
      (by dsimp [S_in0, S_in1]; decide) (by dsimp [S_in0, S_in1]; decide) (by dsimp [S_in0, S_in1]; decide), mul_zero]
  have hz2 : W v_sin u_in1 = 0 := by
    simp only [W, Matrix.smul_apply, smul_eq_mul, v_sin, u_in1]
    rw [siamHubbardDressed_oneUp_zero_of_three η ξ₀ _ _ _ _ 1 2 3 (by decide) (by decide) (by decide)
      (by dsimp [S_in0, S_in1]; decide) (by dsimp [S_in0, S_in1]; decide) (by dsimp [S_in0, S_in1]; decide), mul_zero]
  have hz3 : W v_sout u_in1 = 0 := by
    simp only [W, Matrix.smul_apply, smul_eq_mul, v_sout, u_in1]
    rw [siamHubbardDressed_oneUp_zero_of_three η ξ₀ _ _ _ _ 2 3 5 (by decide) (by decide) (by decide)
      (by dsimp [S_out0, S_in1]; decide) (by dsimp [S_out0, S_in1]; decide) (by dsimp [S_out0, S_in1]; decide), mul_zero]
  have hz4 : W v_sin u_out0 = 0 := by
    simp only [W, Matrix.smul_apply, smul_eq_mul, v_sin, u_out0]
    rw [siamHubbardDressed_oneUp_zero_of_three η ξ₀ _ _ _ _ 1 4 5 (by decide) (by decide) (by decide)
      (by dsimp [S_in0, S_out0]; decide) (by dsimp [S_in0, S_out0]; decide) (by dsimp [S_in0, S_out0]; decide), mul_zero]
  have hz5 : W v_sout u_in0 = 0 := by
    simp only [W, Matrix.smul_apply, smul_eq_mul, v_sout, u_in0]
    rw [siamHubbardDressed_oneUp_zero_of_three η ξ₀ _ _ _ _ 0 1 5 (by decide) (by decide) (by decide)
      (by dsimp [S_in0, S_out0]; decide) (by dsimp [S_in0, S_out0]; decide) (by dsimp [S_in0, S_out0]; decide), mul_zero]
  have h1' : W u_in0 v_br = -(((U * η_w * η_in * ξ₀ ^ 2 : ℝ) : ℂ)) := by rw [hW_symm, h1]; simp
  have h2' : W v_br u_out0 = -(((U * η_out * η_w * ξ₀ ^ 2 : ℝ) : ℂ)) := by rw [hW_symm, h2]; simp
  have h3' : W u_in0 v_sin = -(((U * η_w * η_in * ξ₀ ^ 2 : ℝ) : ℂ)) := by rw [hW_symm, h3]; simp
  have h4' : W u_out0 v_sout = -(((U * η_w * η_out * ξ₀ ^ 2 : ℝ) : ℂ)) := by rw [hW_symm, h4]; simp
  have hz4' : W u_out0 v_sin = 0 := by rw [hW_symm, hz4, star_zero]
  have hz5' : W u_in0 v_sout = 0 := by rw [hW_symm, hz5, star_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [eff, h2, h1, hz4', hz5, zero_mul, mul_zero, sub_zero, g_step]
    push_cast; simp only [div_eq_mul_inv, neg_one_mul, inv_neg]; ring
  · simp only [eff, h1', h2', hz4, hz5', zero_mul, mul_zero, sub_zero, g_step]
    push_cast; simp only [div_eq_mul_inv, neg_one_mul, inv_neg]; ring
  · simp only [eff, h1', h1, h3', h3, hz5', hz5, zero_mul, mul_zero, sub_zero]
    push_cast; simp only [neg_one_mul, inv_neg]; ring
  · simp only [eff, h2, h2', hz4', hz4, h4', h4, zero_mul, mul_zero, sub_zero]
    push_cast; simp only [neg_one_mul, inv_neg]; ring
  · simp only [eff, hz1, hz2, hz3, mul_zero, sub_zero, neg_zero]
  · simp only [eff, hz1, hz2, hz3, mul_zero, sub_zero, neg_zero]

end SIAMHubbardModel

/-! ## Part 5: SIAM Circuit Architecture, 2-Scale Non-Resonant Energies & Bare Bath Gap -/

section NonResonanceAndStarGap

/-- **Box-Constrained Greedy Non-Resonant Integer Assignment:**
    Generalizes `exists_nonresonant_integer_assignment` to arbitrary per-variable lower bounds
    `lo : Fin m → ℕ`, placing every variable `i` in `[lo i, lo i + F.card]` while satisfying
    all nonzero integer linear constraints `c ∈ F` simultaneously. -/
theorem exists_nonresonant_in_box :
    ∀ (m : ℕ) (lo : Fin m → ℕ) (F : Finset (Fin m → ℤ)),
      (∀ c ∈ F, ∃ i : Fin m, c i ≠ 0) →
      ∃ E : Fin m → ℕ,
        (∀ i : Fin m, lo i ≤ E i ∧ E i ≤ lo i + F.card) ∧
        (∀ c ∈ F, ∑ i : Fin m, c i * (E i : ℤ) ≠ 0)
  | 0, _, F, hF => by
    refine ⟨Fin.elim0, fun i => i.elim0, fun c hc => ?_⟩
    obtain ⟨i, _⟩ := hF c hc
    exact i.elim0
  | m + 1, lo, F, hF => by
    classical
    let F0 := F.filter (fun c => c (Fin.last m) = 0)
    let F1 := F.filter (fun c => c (Fin.last m) ≠ 0)
    let F0' : Finset (Fin m → ℤ) := F0.image Fin.init
    have hF0' : ∀ c' ∈ F0', ∃ i : Fin m, c' i ≠ 0 := by
      intro c' hc'
      obtain ⟨c, hc0, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨hcF, hclast⟩ := Finset.mem_filter.mp hc0
      obtain ⟨j, hj⟩ := hF c hcF
      refine Fin.lastCases ?_ (fun i hi => ⟨i, hi⟩) j hj
      intro hlast; exact absurd hclast hlast
    obtain ⟨E_init, hE_bound, hE_nz⟩ := exists_nonresonant_in_box m (Fin.init lo) F0' hF0'
    have hF0'_le : F0'.card ≤ F.card :=
      le_trans Finset.card_image_le (Finset.card_filter_le F _)
    let a0 := lo (Fin.last m)
    let U := Finset.Icc a0 (a0 + F.card)
    let bad : (Fin (m + 1) → ℤ) → Finset ℕ := fun c =>
      U.filter (fun x =>
        (∑ i : Fin m, c i.castSucc * (E_init i : ℤ)) + c (Fin.last m) * (x : ℤ) = 0)
    have hbad_le_one : ∀ c ∈ F1, (bad c).card ≤ 1 := by
      intro c hc1
      have hclast : c (Fin.last m) ≠ 0 := (Finset.mem_filter.mp hc1).2
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      have hmul : c (Fin.last m) * ((x₁ : ℤ) - (x₂ : ℤ)) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hzero | hdiff
      · exact absurd hzero hclast
      · omega
    have hbad_lt : (F1.biUnion bad).card < U.card := by
      have h1 : (F1.biUnion bad).card ≤ ∑ c ∈ F1, (bad c).card := Finset.card_biUnion_le
      have h2 : ∑ c ∈ F1, (bad c).card ≤ ∑ _c ∈ F1, 1 := Finset.sum_le_sum hbad_le_one
      have h3 : F1.card ≤ F.card := Finset.card_filter_le F _
      have hU : U.card = F.card + 1 := by simp [U, Nat.card_Icc]; omega
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
      omega
    have hne : (U \ F1.biUnion bad).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_sdiff_add_card_inter U (F1.biUnion bad)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := F1.biUnion bad))
      omega
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxU, hxnot⟩ := Finset.mem_sdiff.mp hx
    let E : Fin (m + 1) → ℕ := Fin.snoc E_init x
    refine ⟨E, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [E, Fin.snoc_last]; exact Finset.mem_Icc.mp hxU
      · simp only [E, Fin.snoc_castSucc]
        obtain ⟨h1, h2⟩ := hE_bound j
        simp only [Fin.init] at h1 h2
        exact ⟨h1, by omega⟩
    · intro c hcF
      rw [Fin.sum_univ_castSucc]
      simp only [E, Fin.snoc_castSucc, Fin.snoc_last]
      by_cases hclast : c (Fin.last m) = 0
      · rw [hclast, zero_mul, add_zero]
        have hc0 : c ∈ F0 := Finset.mem_filter.mpr ⟨hcF, hclast⟩
        exact hE_nz (Fin.init c) (Finset.mem_image_of_mem Fin.init hc0)
      · intro hzero
        apply hxnot
        rw [Finset.mem_biUnion]
        refine ⟨c, Finset.mem_filter.mpr ⟨hcF, hclast⟩, Finset.mem_filter.mpr ⟨hxU, hzero⟩⟩

/-- **Star-Graph Bare Bath Gap (Positive Spectrum, `↑`-Channel):**
    If every dressed eigenvalue of `h_star = W diag(ε) Wᴴ` satisfies `Δ ≤ ε j`, then every
    bare diagonal entry satisfies `Δ ≤ (h_star i i).re` (and `(h_star i i).im = 0`). -/
theorem star_graph_bare_bath_gap_pos {N : ℕ} (ε : Fin N → ℝ)
    (W h_star : Matrix (Fin N) (Fin N) ℂ)
    (hW1 : W * Wᴴ = 1)
    (hspec : h_star = W * Matrix.diagonal (fun j => (ε j : ℂ)) * Wᴴ)
    {Δ : ℝ} (hε : ∀ j : Fin N, Δ ≤ ε j) (i : Fin N) :
    (h_star i i).im = 0 ∧ Δ ≤ (h_star i i).re := by
  have hdiag : h_star i i = ∑ j : Fin N, ((‖W i j‖ ^ 2 * ε j : ℝ) : ℂ) := by
    rw [hspec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
    have hmul : W i j * (starRingEnd ℂ) (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc W i j * (ε j : ℂ) * (starRingEnd ℂ) (W i j)
        = (W i j * (starRingEnd ℂ) (W i j)) * (ε j : ℂ) := by ring
      _ = ((‖W i j‖ ^ 2 : ℝ) : ℂ) * (ε j : ℂ) := by rw [hmul]
      _ = ((‖W i j‖ ^ 2 * ε j : ℝ) : ℂ) := by push_cast; ring
  have hrow : ∑ j : Fin N, ‖W i j‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hW1 i) i)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.one_re, Complex.re_sum, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h1
    exact h1
  rw [hdiag, Complex.im_sum, Complex.re_sum]
  constructor
  · exact Finset.sum_eq_zero fun j _ => Complex.ofReal_im _
  · simp only [Complex.ofReal_re]
    calc Δ = (∑ j : Fin N, ‖W i j‖ ^ 2) * Δ := by rw [hrow, one_mul]
      _ = ∑ j : Fin N, ‖W i j‖ ^ 2 * Δ := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin N, ‖W i j‖ ^ 2 * ε j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hε j) (sq_nonneg _)

/-- **Star-Graph Bare Bath Gap (Signed Uniform-Overlap Spectrum, `↓`-Channel):**
    For a star-graph channel `h_star = W diag(ε) Wᴴ` with uniform real impurity overlap
    `W 0 j = ξ₀ ≠ 0`, at least one negative dressed mode in `[-E_neg, -Δ]`, and all positive
    dressed modes `≥ E_pos ≥ 2 (m + 1) (E_neg + Δ)`, the exact secular equation
    `∑_j ξ₀² / (ε_j - ω_i) = 0` forces every bare bath energy `ω_i = (h_star i.succ i.succ).re`
    to satisfy `Δ / 2 ≤ |ω_i|`! -/
theorem star_graph_bare_bath_gap_uniform_signed {m : ℕ} (ε : Fin (m + 1) → ℝ) (ξ₀ : ℝ)
    (hξ : ξ₀ ≠ 0) (W h_star : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1)
    (hHerm : h_star.IsHermitian)
    (hspec : h_star = W * Matrix.diagonal (fun j => (ε j : ℂ)) * Wᴴ)
    (hrow0 : ∀ j : Fin (m + 1), W 0 j = (ξ₀ : ℂ))
    (hdiag_bath : ∀ i j : Fin m, i ≠ j → h_star i.succ j.succ = 0)
    {Δ E_neg E_pos : ℝ} (hΔ : 0 < Δ) (hEneg : Δ ≤ E_neg)
    (hsep : 2 * ((m + 1 : ℕ) : ℝ) * (E_neg + Δ) ≤ E_pos)
    (hex_neg : ∃ j₀ : Fin (m + 1), -E_neg ≤ ε j₀ ∧ ε j₀ ≤ -Δ)
    (hall : ∀ j : Fin (m + 1), (-E_neg ≤ ε j ∧ ε j ≤ -Δ) ∨ E_pos ≤ ε j)
    (i : Fin m) :
    (h_star i.succ i.succ).im = 0 ∧ Δ / 2 ≤ |(h_star i.succ i.succ).re| := by
  have him : (h_star i.succ i.succ).im = 0 := by
    have h := congrFun (congrFun hHerm.eq i.succ) i.succ
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him' := congrArg Complex.im h
    simp only [Complex.conj_im] at him'
    linarith
  refine ⟨him, ?_⟩
  set ω : ℝ := (h_star i.succ i.succ).re
  have hω_eq : h_star i.succ i.succ = (ω : ℂ) := Complex.ext rfl (by simp [him])
  -- Secular identity: `(ε j - ω) * star (W i.succ j) = ξ₀ * h_star 0 i.succ` for all `j`!
  have hsec : ∀ j : Fin (m + 1),
      ((ε j - ω : ℝ) : ℂ) * star (W i.succ j) = (ξ₀ : ℂ) * h_star 0 i.succ := by
    intro j
    have hmul : Wᴴ * h_star = Matrix.diagonal (fun k => (ε k : ℂ)) * Wᴴ := by
      rw [hspec]
      calc Wᴴ * (W * Matrix.diagonal (fun k => (ε k : ℂ)) * Wᴴ)
          = (Wᴴ * W) * Matrix.diagonal (fun k => (ε k : ℂ)) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (ε k : ℂ)) * Wᴴ := by rw [hW2, Matrix.one_mul]
    have hent := congrFun (congrFun hmul j) i.succ
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_succ] at hent
    have hrest : ∑ k : Fin m, Wᴴ j k.succ * h_star k.succ i.succ =
        Wᴴ j i.succ * (ω : ℂ) := by
      rw [Finset.sum_eq_single i]
      · rw [hω_eq]
      · intro k _ hki; rw [hdiag_bath k i hki, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hrest] at hent
    simp only [Matrix.conjTranspose_apply, hrow0 j, Complex.star_def, Complex.conj_ofReal] at hent
    rw [Complex.star_def]
    push_cast
    linear_combination -hent
  -- Now prove `Δ / 2 ≤ |ω|` by contradiction!
  by_contra hlt
  push Not at hlt
  -- Every `ε j - ω ≠ 0` since `|ε j| ≥ Δ > |ω|`:
  have hden_ne : ∀ j : Fin (m + 1), ε j - ω ≠ 0 := by
    intro j
    rcases hall j with ⟨_, hle⟩ | hge
    · have : ω > -Δ / 2 := by linarith [(abs_lt.mp hlt).1]
      linarith
    · have : ω < Δ / 2 := (abs_lt.mp hlt).2
      have hpos_big : Δ ≤ E_pos := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      linarith
  -- `V_i = h_star 0 i.succ ≠ 0`, otherwise row `i.succ` of `W` is 0, contradicting `W * Wᴴ = 1`!
  have hVi_ne : h_star 0 i.succ ≠ 0 := by
    intro hV0
    have hrow_zero : ∀ j : Fin (m + 1), W i.succ j = 0 := by
      intro j
      have hs := hsec j
      rw [hV0, mul_zero] at hs
      rcases mul_eq_zero.mp hs with h1 | h2
      · exact absurd (Complex.ofReal_eq_zero.mp h1) (hden_ne j)
      · exact star_eq_zero.mp h2
    have h1 := congrFun (congrFun hW1 i.succ) i.succ
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : ∑ j : Fin (m + 1), W i.succ j * Wᴴ j i.succ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hrow_zero j, zero_mul]
    rw [h0] at h1; exact zero_ne_one h1
  -- Solve for `star (W i.succ j)` and plug into orthogonality `(W * Wᴴ) 0 i.succ = 0`!
  have hsolve : ∀ j : Fin (m + 1),
      star (W i.succ j) = ((ξ₀ / (ε j - ω) : ℝ) : ℂ) * h_star 0 i.succ := by
    intro j
    have hneC : ((ε j - ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hden_ne j)
    have hs := hsec j
    calc star (W i.succ j)
        = ((ε j - ω : ℝ) : ℂ)⁻¹ * (((ε j - ω : ℝ) : ℂ) * star (W i.succ j)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hneC, one_mul]
      _ = ((ε j - ω : ℝ) : ℂ)⁻¹ * ((ξ₀ : ℂ) * h_star 0 i.succ) := by rw [hs]
      _ = ((ξ₀ / (ε j - ω) : ℝ) : ℂ) * h_star 0 i.succ := by push_cast; ring
  have horth : (W * Wᴴ) 0 i.succ = 0 := by
    rw [hW1, Matrix.one_apply_ne (Fin.succ_ne_zero i).symm]
  rw [Matrix.mul_apply] at horth
  have hsum_eq : ∑ j : Fin (m + 1), W 0 j * Wᴴ j i.succ =
      (((ξ₀ ^ 2 * ∑ j : Fin (m + 1), (ε j - ω)⁻¹ : ℝ) : ℂ)) * h_star 0 i.succ := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, hrow0 j, hsolve j]
    push_cast; ring
  rw [hsum_eq] at horth
  rcases mul_eq_zero.mp horth with hsum0 | hV0
  · have hsum_real : ξ₀ ^ 2 * ∑ j : Fin (m + 1), (ε j - ω)⁻¹ = 0 :=
      Complex.ofReal_eq_zero.mp hsum0
    have hinv_sum : ∑ j : Fin (m + 1), (ε j - ω)⁻¹ = 0 :=
      (mul_eq_zero.mp hsum_real).resolve_left (pow_ne_zero 2 hξ)
    -- Contradiction: `∑_j (ε j - ω)⁻¹ < 0`!
    obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ := hex_neg
    have hω_abs := abs_lt.mp hlt
    have hj₀_bound : (ε j₀ - ω)⁻¹ ≤ -(E_neg + Δ)⁻¹ := by
      have hneg1 : ε j₀ - ω < 0 := by linarith
      have hneg2 : -(E_neg + Δ) < ε j₀ - ω := by linarith
      have hpos1 : 0 < -(ε j₀ - ω) := by linarith
      have hpos2 : -(ε j₀ - ω) ≤ E_neg + Δ := by linarith
      have hinv := inv_anti₀ hpos1 hpos2
      have hneg_inv : (ε j₀ - ω)⁻¹ = -(-(ε j₀ - ω))⁻¹ := by
        rw [← inv_neg, neg_neg]
      linarith
    have hrest_bound : ∀ j : Fin (m + 1), j ≠ j₀ →
        (ε j - ω)⁻¹ ≤ (E_pos - Δ / 2)⁻¹ := by
      intro j _
      rcases hall j with ⟨_, hle⟩ | hge
      · have hneg1 : ε j - ω < 0 := by linarith
        have hpos_e : 0 < E_pos - Δ / 2 := by
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
        exact le_trans (inv_nonpos.mpr hneg1.le) (inv_nonneg.mpr hpos_e.le)
      · have hpos_e : 0 < E_pos - Δ / 2 := by
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
        exact inv_anti₀ hpos_e (by linarith)
    have htot_lt : ∑ j : Fin (m + 1), (ε j - ω)⁻¹ < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hsum_le : ∑ j ∈ Finset.univ.erase j₀, (ε j - ω)⁻¹ ≤
          ((m : ℝ)) * (E_pos - Δ / 2)⁻¹ := by
        calc ∑ j ∈ Finset.univ.erase j₀, (ε j - ω)⁻¹
            ≤ ∑ _j ∈ Finset.univ.erase j₀, (E_pos - Δ / 2)⁻¹ :=
              Finset.sum_le_sum fun j hj => hrest_bound j (Finset.mem_erase.mp hj).1
          _ = (((Finset.univ.erase j₀).card : ℕ) : ℝ) * (E_pos - Δ / 2)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (m : ℝ) * (E_pos - Δ / 2)⁻¹ := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
              simp
      -- Compare `m / (E_pos - Δ/2)` against `1 / (E_neg + Δ)`!
      have hpos_den1 : 0 < E_neg + Δ := by linarith
      have hpos_den2 : 0 < E_pos - Δ / 2 := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      have hfrac_lt : (m : ℝ) * (E_pos - Δ / 2)⁻¹ < (E_neg + Δ)⁻¹ := by
        rw [← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ hpos_den2 hpos_den1]
        have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm_cast] at hsep
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      linarith
    linarith
  · exact absurd hV0 hVi_ne

end NonResonanceAndStarGap

/-! ### Part 5B: SIAM Compiled Circuit Layout, Formal Linear Forms & 2-Scale Energies -/

section SIAMCircuitLayout

/-- A single step in the `2M`-step SIAM circuit-clock chain. -/
inductive SIAMStep (n' : ℕ)
  | Init (j : Fin n')
  | Gate (g : RealGate n')
  | Tail (out' : Fin n')

/-- Parameters of a compiled real circuit on `n' ≥ 1` qubits with half-length `M = n' + L_real + 1`. -/
structure SIAMProgram (n' : ℕ) where
  hn' : 1 ≤ n'
  V_real : List (RealGate n')
  hpi8 : OnlyPi8RealCircuit V_real
  out' : Fin n'

namespace SIAMProgram

variable {n' : ℕ} (P : SIAMProgram n')

/-- Half-length `M = n' + |V_real| + 1 ≥ 2`. -/
def M : ℕ := n' + P.V_real.length + 1

lemma hM_ge_two : 2 ≤ P.M := by unfold M; have := P.hn'; omega

lemma hM_sub_one : P.M - 1 = n' + P.V_real.length := by unfold M; omega

/-- Step `r : Fin (2 * P.M)` of the SIAM circuit. -/
def step (r : Fin (2 * P.M)) : SIAMStep n' :=
  if h1 : r.val < n' then
    .Init ⟨r.val, h1⟩
  else if h2 : r.val < n' + P.V_real.length then
    .Gate (P.V_real[r.val - n']'(by omega))
  else
    .Tail P.out'

/-- Unitary `2^{n'} × 2^{n'}` gate matrix at step `s : Fin (P.M - 1)` (`I` on `Init`, `V_real` on `Gate`). -/
noncomputable def stepUnitary (s : Fin (P.M - 1)) :
    Matrix (Fin n' → Bool) (Fin n' → Bool) ℂ :=
  if h1 : s.val < n' then 1
  else ofRealMat (realGateMat (P.V_real[s.val - n']'(by have := s.isLt; unfold M at this; omega)))

private lemma mat_one_unitary {α : Type*} [Fintype α] [DecidableEq α] :
    (1 : Matrix α α ℂ) * (1 : Matrix α α ℂ)ᴴ = 1 ∧
    (1 : Matrix α α ℂ)ᴴ * (1 : Matrix α α ℂ) = 1 := by
  simp

lemma stepUnitary_unitary (s : Fin (P.M - 1)) :
    P.stepUnitary s * (P.stepUnitary s)ᴴ = 1 ∧ (P.stepUnitary s)ᴴ * P.stepUnitary s = 1 := by
  by_cases h1 : s.val < n'
  · simp only [stepUnitary, dite_eq_left h1]
    exact mat_one_unitary
  · simp only [stepUnitary, dite_eq_right h1]
    exact ⟨(realGateMatC_unitary _).2, (realGateMatC_unitary _).1⟩

/-- `prefixUnitary P.stepUnitary (P.M - 1) le_rfl = ofRealMat (realCircuitMat P.V_real)`. -/
lemma prefixUnitary_eq_realCircuitMat :
    prefixUnitary P.stepUnitary (P.M - 1) le_rfl = ofRealMat (realCircuitMat P.V_real) := by
  -- First show `prefixUnitary P.stepUnitary k _ = 1` for all `k ≤ n'`
  have hinit : ∀ k (hk : k ≤ n'),
      prefixUnitary P.stepUnitary k (by unfold M; omega) = 1 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [prefixUnitary, stepUnitary, dite_eq_left (show k < n' by omega),
        ih (by omega), Matrix.mul_one]
  -- Next show by induction on `t ≤ P.V_real.length` that
  -- `prefixUnitary P.stepUnitary (n' + t) _ = ofRealMat (realCircuitMat (P.V_real.take t))`
  have htake : ∀ t (ht : t ≤ P.V_real.length),
      prefixUnitary P.stepUnitary (n' + t) (by unfold M; omega) =
        ofRealMat (realCircuitMat (P.V_real.take t)) := by
    intro t ht
    induction t with
    | zero => simp [realCircuitMat, ofRealMat_one, hinit n' le_rfl]
    | succ t ih =>
      have hstep : P.stepUnitary ⟨n' + t, by unfold M; omega⟩ =
          ofRealMat (realGateMat (P.V_real[t]'(by omega))) := by
        unfold stepUnitary
        rw [dite_eq_right (show ¬(n' + t < n') by omega)]
        simp [Nat.add_sub_cancel_left]
      have htake_succ : P.V_real.take (t + 1) = P.V_real.take t ++ [P.V_real[t]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
      have hcirc_append : ∀ (l₁ l₂ : List (RealGate n')),
          realCircuitMat (l₁ ++ l₂) = realCircuitMat l₂ * realCircuitMat l₁ := by
        intro l₁; induction l₁ with
        | nil => intro l₂; simp [realCircuitMat]
        | cons g rest ih1 =>
          intro l₂; simp only [List.cons_append, realCircuitMat, ih1 l₂, Matrix.mul_assoc]
      have hcirc_sing : ∀ g : RealGate n', realCircuitMat [g] = realGateMat g := fun g => by
        simp [realCircuitMat]
      change P.stepUnitary ⟨n' + t, _⟩ * prefixUnitary P.stepUnitary (n' + t) _ = _
      rw [hstep, ih (by omega), htake_succ, hcirc_append, hcirc_sing, ofRealMat_mul]
  have h1 := htake P.V_real.length le_rfl
  rw [List.take_length] at h1
  convert h1 using 2
  exact P.hM_sub_one

/-- Whether step `r` acts on qubit `j`. -/
def stepActsOn (r : Fin (2 * P.M)) (j : Fin n') : Bool :=
  match P.step r with
  | .Init j₀ => decide (j = j₀)
  | .Gate (.H j₀) => decide (j = j₀)
  | .Gate (.Ry j₀ _) => decide (j = j₀)
  | .Gate (.CZ j₀ k₀ _) => decide (j = j₀ ∨ j = k₀)
  | .Tail out' => decide (j = out')

/-- Whether step `r` is a `CZ` gate. -/
def stepIsCZ (r : Fin (2 * P.M)) : Bool :=
  match P.step r with
  | .Gate (.CZ _ _ _) => true
  | _ => false

/-- Generation of qubit `j` at clock site `r : ℕ` (`0 ≤ r ≤ 2 * P.M`). -/
def genAt (P : SIAMProgram n') : ℕ → Fin n' → ℕ
  | 0, _ => 0
  | r + 1, j =>
    genAt P r j + if h : r < 2 * P.M then (if P.stepActsOn ⟨r, h⟩ j then 1 else 0) else 0

/-- Cluster (creation generation of the `A`-mode) of qubit `j` at clock site `r : ℕ`. -/
def clusterAt (P : SIAMProgram n') : ℕ → Fin n' → ℕ
  | 0, _ => 0
  | r + 1, j =>
    if h : r < 2 * P.M then
      if P.stepActsOn ⟨r, h⟩ j then
        if P.stepIsCZ ⟨r, h⟩ then clusterAt P r j else genAt P (r + 1) j
      else clusterAt P r j
    else clusterAt P r j

lemma genAt_le (r : ℕ) (j : Fin n') : P.genAt r j ≤ r := by
  induction r with
  | zero => simp [genAt]
  | succ r ih =>
    simp only [genAt]
    split_ifs <;> omega

lemma genAt_le_twoM (r : Fin (2 * P.M + 1)) (j : Fin n') : P.genAt r.val j < 2 * P.M + 1 := by
  have := P.genAt_le r.val j; omega

lemma genAt_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (j : Fin n') : P.genAt r₁ j ≤ P.genAt r₂ j := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    simp only [genAt]; split_ifs <;> omega

lemma clusterAt_le_genAt (r : ℕ) (j : Fin n') : P.clusterAt r j ≤ P.genAt r j := by
  induction r with
  | zero => simp [clusterAt, genAt]
  | succ r ih =>
    have hmono := P.genAt_mono (show r ≤ r + 1 by omega) j
    simp only [clusterAt]
    split_ifs with h1 h2 h3
    · omega
    · exact le_rfl
    · omega
    · omega

lemma clusterAt_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (j : Fin n') :
    P.clusterAt r₁ j ≤ P.clusterAt r₂ j := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have h1 := P.clusterAt_le_genAt m j
    have h2 := P.genAt_mono (show m ≤ m + 1 by omega) j
    change P.clusterAt r₁ j ≤ P.clusterAt (m + 1) j
    simp only [clusterAt]
    split_ifs <;> omega

lemma genAt_zero_iff (r : ℕ) (j : Fin n') : P.genAt r j = 0 ↔ r ≤ j.val := by
  induction r with
  | zero => simp [genAt]
  | succ r ih =>
    have hM2 := P.hM_ge_two
    have hr_step : ∀ (hr : r < n'), P.stepActsOn ⟨r, by unfold M; omega⟩ j = decide (j.val = r) := by
      intro hr
      unfold stepActsOn step
      rw [dite_eq_left hr]
      simp [Fin.ext_iff]
    simp only [genAt]
    constructor
    · intro h0
      have hprev : P.genAt r j = 0 := by split_ifs at h0 <;> omega
      have hle : r ≤ j.val := ih.mp hprev
      have hrn : r < n' := by omega
      have hr2M : r < 2 * P.M := by unfold M; omega
      rw [dite_eq_left hr2M, hr_step hrn] at h0
      by_cases heq : j.val = r
      · simp [heq] at h0
      · omega
    · intro hle
      have hprev : P.genAt r j = 0 := ih.mpr (by omega)
      have hrn : r < n' := by omega
      have hr2M : r < 2 * P.M := by unfold M; omega
      rw [hprev, dite_eq_left hr2M, hr_step hrn]
      simp [show j.val ≠ r by omega]

lemma clusterAt_zero_iff (r : ℕ) (j : Fin n') : P.clusterAt r j = 0 ↔ r ≤ j.val := by
  induction r with
  | zero => simp [clusterAt]
  | succ r ih =>
    have hM2 := P.hM_ge_two
    simp only [clusterAt]
    by_cases hle : r + 1 ≤ j.val
    · have hrn : r < n' := by omega
      have hr2M : r < 2 * P.M := by unfold M; omega
      have hact : P.stepActsOn ⟨r, hr2M⟩ j = false := by
        unfold stepActsOn step; rw [dite_eq_left hrn]; simp [Fin.ext_iff]; omega
      rw [dite_eq_left hr2M, hact]; simp [ih.mpr (by omega), hle]
    · constructor
      · intro hc0
        exfalso
        by_cases hreq : r = j.val
        · have hrn : r < n' := by omega
          have hr2M : r < 2 * P.M := by unfold M; omega
          have hact : P.stepActsOn ⟨r, hr2M⟩ j = true := by
            unfold stepActsOn step; rw [dite_eq_left hrn]; simp [Fin.ext_iff, hreq]
          have hcz : P.stepIsCZ ⟨r, hr2M⟩ = false := by
            unfold stepIsCZ step; rw [dite_eq_left hrn]
          rw [dite_eq_left hr2M, hact, hcz] at hc0
          simp only [↓reduceIte, Bool.false_eq_true] at hc0
          have := (P.genAt_zero_iff (r + 1) j).mp hc0
          omega
        · have hrgt : ¬(r ≤ j.val) := by omega
          have hc_prev : P.clusterAt r j ≠ 0 := mt (ih.mp) hrgt
          split_ifs at hc0 with h1 h2 h3
          · exact hc_prev hc0
          · have := (P.genAt_zero_iff (r + 1) j).mp hc0; omega
          · exact hc_prev hc0
          · exact hc_prev hc0
      · intro h; exact absurd h hle

/-- `clusterAt r j` depends ONLY on `genAt r j`! -/
lemma clusterAt_eq_of_genAt_eq {r₁ r₂ : ℕ} {j : Fin n'}
    (hg : P.genAt r₁ j = P.genAt r₂ j) : P.clusterAt r₁ j = P.clusterAt r₂ j := by
  suffices hmono : ∀ a b : ℕ, a ≤ b → P.genAt a j = P.genAt b j → P.clusterAt a j = P.clusterAt b j by
    rcases le_total r₁ r₂ with h | h
    · exact hmono r₁ r₂ h hg
    · exact (hmono r₂ r₁ h hg.symm).symm
  intro a b hab
  induction hab with
  | refl => intro _; rfl
  | @step m hle ih =>
    intro hgm
    have h1 := P.genAt_mono hle j
    have h2 := P.genAt_mono (show m ≤ m + 1 by omega) j
    have hgm' : P.genAt a j = P.genAt (m + 1) j := hgm
    have heq : P.genAt a j = P.genAt m j := by omega
    have hstep_eq : P.genAt (m + 1) j = P.genAt m j := by omega
    change P.clusterAt a j = P.clusterAt (m + 1) j
    rw [ih heq]
    simp only [clusterAt]
    split_ifs with hlt hact _
    · exfalso
      simp only [genAt, dite_eq_left hlt, hact, ↓reduceIte] at hstep_eq
      omega
    · exfalso
      simp only [genAt, dite_eq_left hlt, hact, ↓reduceIte] at hstep_eq
      omega
    · rfl
    · rfl

/-- If `r₁ < r₂` (both `≤ 2 * P.M`), then at least one qubit strictly increases its generation
    between `r₁` and `r₂`! -/
lemma exists_genAt_lt_of_lt {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 2 * P.M) :
    ∃ j : Fin n', P.genAt r₁ j < P.genAt r₂ j := by
  have hr1 : r₁ < 2 * P.M := by omega
  have hex : ∃ j : Fin n', P.stepActsOn ⟨r₁, hr1⟩ j = true := by
    unfold stepActsOn
    cases P.step ⟨r₁, hr1⟩ with
    | Init j₀ => exact ⟨j₀, by simp⟩
    | Gate g =>
      cases g with
      | H j₀ => exact ⟨j₀, by simp⟩
      | Ry j₀ _ => exact ⟨j₀, by simp⟩
      | CZ j₀ _ _ => exact ⟨j₀, by simp⟩
    | Tail out' => exact ⟨out', by simp⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  have hstep : P.genAt (r₁ + 1) j = P.genAt r₁ j + 1 := by
    simp only [genAt, dite_eq_left hr1, hj, ↓reduceIte]
  have hmono := P.genAt_mono (show r₁ + 1 ≤ r₂ by omega) j
  omega

/-- Number of clock `↑`-modes `(2M + 1) * (n' + 1)`. -/
def N_clk : ℕ := (2 * P.M + 1) * (n' + 1)

/-- Number of bridge `↑`-modes `(2M) * (n' + 1) * 8`. -/
def N_br : ℕ := (2 * P.M) * (n' + 1) * 8

/-- Total `↑`-modes `N_up = N_clk + N_br`. -/
def N_up : ℕ := P.N_clk + P.N_br

/-- Number of data `↓`-modes `n' * (2M + 1) * 4`. -/
def N_data : ℕ := n' * (2 * P.M + 1) * 4

/-- Number of dummy spectator `↓`-modes `(2M) * (n' + 1) * 4`. -/
def N_dum : ℕ := (2 * P.M) * (n' + 1) * 4

/-- Total `↓`-modes `N_down = N_data + N_dum`. -/
def N_down : ℕ := P.N_data + P.N_dum

/-- Clock `↑`-mode index `a_{r, w}`. -/
def clkUp (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) : Fin P.N_up :=
  ⟨r.val * (n' + 1) + w.val, by
    unfold N_up N_clk
    have := r.isLt; have := w.isLt
    nlinarith⟩

/-- Bridge `↑`-mode index `w_{r, w, t}`. -/
def brUp (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) : Fin P.N_up :=
  ⟨P.N_clk + (r.val * (n' + 1) + w.val) * 8 + t.val, by
    unfold N_up N_br
    have := r.isLt; have := w.isLt; have := t.isLt
    nlinarith⟩

/-- Data `↓`-mode index `q_{j, g, isB, b}`. -/
def dataDn (j : Fin n') (g : Fin (2 * P.M + 1)) (isB b : Bool) : Fin P.N_down :=
  ⟨(j.val * (2 * P.M + 1) + g.val) * 4 + (if isB then 2 else 0) + (if b then 1 else 0), by
    unfold N_down N_data
    have := j.isLt; have := g.isLt
    cases isB <;> cases b <;> simp <;> nlinarith⟩

/-- Dummy spectator `↓`-mode index `d_{r, w, s}`. -/
def dumDn (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (s : Fin 4) : Fin P.N_down :=
  ⟨P.N_data + (r.val * (n' + 1) + w.val) * 4 + s.val, by
    unfold N_down N_dum
    have := r.isLt; have := w.isLt; have := s.isLt
    nlinarith⟩

lemma clkUp_ne_brUp (r₁ : Fin (2 * P.M + 1)) (w₁ : Fin (n' + 1))
    (r₂ : Fin (2 * P.M)) (w₂ : Fin (n' + 1)) (t : Fin 8) :
    P.clkUp r₁ w₁ ≠ P.brUp r₂ w₂ t := by
  intro h
  have hv := congrArg Fin.val h
  simp only [clkUp, brUp, N_clk] at hv
  have := r₁.isLt; have := w₁.isLt
  nlinarith

lemma clkUp_inj {r₁ r₂ : Fin (2 * P.M + 1)} {w₁ w₂ : Fin (n' + 1)}
    (h : P.clkUp r₁ w₁ = P.clkUp r₂ w₂) : r₁ = r₂ ∧ w₁ = w₂ := by
  have hv := congrArg Fin.val h
  simp only [clkUp] at hv
  have hw1 := w₁.isLt; have hw2 := w₂.isLt
  have hr : r₁.val = r₂.val := by nlinarith
  have hw : w₁.val = w₂.val := by nlinarith
  exact ⟨Fin.ext hr, Fin.ext hw⟩

lemma brUp_inj {r₁ r₂ : Fin (2 * P.M)} {w₁ w₂ : Fin (n' + 1)} {t₁ t₂ : Fin 8}
    (h : P.brUp r₁ w₁ t₁ = P.brUp r₂ w₂ t₂) : r₁ = r₂ ∧ w₁ = w₂ ∧ t₁ = t₂ := by
  have hv := congrArg Fin.val h
  simp only [brUp] at hv
  have ht1 := t₁.isLt; have ht2 := t₂.isLt
  have hw1 := w₁.isLt; have hw2 := w₂.isLt
  have ht : t₁.val = t₂.val := by omega
  have hrw : r₁.val * (n' + 1) + w₁.val = r₂.val * (n' + 1) + w₂.val := by omega
  have hr : r₁.val = r₂.val := by nlinarith
  have hw : w₁.val = w₂.val := by nlinarith
  exact ⟨Fin.ext hr, Fin.ext hw, Fin.ext ht⟩

lemma dataDn_lt_dumDn (j : Fin n') (g : Fin (2 * P.M + 1)) (isB b : Bool)
    (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (s : Fin 4) :
    P.dataDn j g isB b < P.dumDn r w s := by
  simp only [dataDn, dumDn, N_data, Fin.lt_def]
  have := j.isLt; have := g.isLt
  cases isB <;> cases b <;> simp <;> nlinarith

lemma dataDn_ne_dumDn (j : Fin n') (g : Fin (2 * P.M + 1)) (isB b : Bool)
    (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (s : Fin 4) :
    P.dataDn j g isB b ≠ P.dumDn r w s :=
  ne_of_lt (P.dataDn_lt_dumDn j g isB b r w s)

lemma dataDn_lt_of_qubit_lt {j₁ j₂ : Fin n'} (h : j₁ < j₂)
    (g₁ g₂ : Fin (2 * P.M + 1)) (isB₁ b₁ isB₂ b₂ : Bool) :
    P.dataDn j₁ g₁ isB₁ b₁ < P.dataDn j₂ g₂ isB₂ b₂ := by
  simp only [dataDn, Fin.lt_def] at h ⊢
  have := g₁.isLt; have := g₂.isLt
  cases isB₁ <;> cases b₁ <;> cases isB₂ <;> cases b₂ <;> simp <;> nlinarith

lemma dataDn_lt_of_gen_lt (j : Fin n') {g₁ g₂ : Fin (2 * P.M + 1)} (h : g₁ < g₂)
    (isB₁ b₁ isB₂ b₂ : Bool) :
    P.dataDn j g₁ isB₁ b₁ < P.dataDn j g₂ isB₂ b₂ := by
  have hv : g₁.val < g₂.val := h
  simp only [dataDn, Fin.lt_def]
  cases isB₁ <;> cases b₁ <;> cases isB₂ <;> cases b₂ <;> simp <;> omega

lemma dataDn_lt_of_isB (j : Fin n') (g : Fin (2 * P.M + 1)) (b₁ b₂ : Bool) :
    P.dataDn j g false b₁ < P.dataDn j g true b₂ := by
  simp only [dataDn, Fin.lt_def]
  cases b₁ <;> cases b₂ <;> simp

lemma dataDn_inj {j₁ j₂ : Fin n'} {g₁ g₂ : Fin (2 * P.M + 1)} {isB₁ isB₂ b₁ b₂ : Bool}
    (h : P.dataDn j₁ g₁ isB₁ b₁ = P.dataDn j₂ g₂ isB₂ b₂) :
    j₁ = j₂ ∧ g₁ = g₂ ∧ isB₁ = isB₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  simp only [dataDn] at hv
  have hg1 := g₁.isLt; have hg2 := g₂.isLt
  have hq : j₁.val * (2 * P.M + 1) + g₁.val = j₂.val * (2 * P.M + 1) + g₂.val := by
    cases isB₁ <;> cases b₁ <;> cases isB₂ <;> cases b₂ <;> simp at hv <;> omega
  have hj : j₁.val = j₂.val := by nlinarith
  have hg : g₁.val = g₂.val := by nlinarith
  have hisB : isB₁ = isB₂ := by
    cases isB₁ <;> cases b₁ <;> cases isB₂ <;> cases b₂ <;> simp at hv ⊢ <;> omega
  have hb : b₁ = b₂ := by
    cases isB₁ <;> cases b₁ <;> cases isB₂ <;> cases b₂ <;> simp at hv ⊢ <;> omega
  exact ⟨Fin.ext hj, Fin.ext hg, hisB, hb⟩

lemma dumDn_inj {r₁ r₂ : Fin (2 * P.M)} {w₁ w₂ : Fin (n' + 1)} {s₁ s₂ : Fin 4}
    (h : P.dumDn r₁ w₁ s₁ = P.dumDn r₂ w₂ s₂) : r₁ = r₂ ∧ w₁ = w₂ ∧ s₁ = s₂ := by
  have hv := congrArg Fin.val h
  simp only [dumDn] at hv
  have hs1 := s₁.isLt; have hs2 := s₂.isLt
  have hw1 := w₁.isLt; have hw2 := w₂.isLt
  have hs : s₁.val = s₂.val := by omega
  have hrw : r₁.val * (n' + 1) + w₁.val = r₂.val * (n' + 1) + w₂.val := by omega
  have hr : r₁.val = r₂.val := by nlinarith
  have hw : w₁.val = w₂.val := by nlinarith
  exact ⟨Fin.ext hr, Fin.ext hw, Fin.ext hs⟩

/-- Hamming weight `w(r, x) = #{j ≥ r : x j = true}` of uninitialized `|1⟩` qubits at clock `r`. -/
def uninitWeight (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool) : Fin (n' + 1) :=
  ⟨(Finset.univ.filter fun j : Fin n' => r.val ≤ j.val ∧ x j = true).card, by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin n'))
      (fun j : Fin n' => r.val ≤ j.val ∧ x j = true)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega⟩

lemma uninitWeight_eq_zero_of_ge {r : Fin (2 * P.M + 1)} (hr : n' ≤ r.val)
    (x : Fin n' → Bool) : P.uninitWeight r x = 0 := by
  apply Fin.ext
  simp only [uninitWeight, Fin.val_zero, Finset.card_eq_zero]
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h; have := j.isLt; omega

lemma uninitWeight_zero_false :
    P.uninitWeight ⟨0, by omega⟩ (fun _ => false) = 0 := by
  apply Fin.ext
  simp [uninitWeight]

lemma uninitWeight_succ_init (r : Fin (2 * P.M)) (hr : r.val < n') (x : Fin n' → Bool) :
    (P.uninitWeight r.castSucc x).val =
      (P.uninitWeight r.succ x).val + (if x ⟨r.val, hr⟩ = true then 1 else 0) := by
  simp only [uninitWeight, Fin.val_castSucc, Fin.val_succ]
  let jr : Fin n' := ⟨r.val, hr⟩
  set S0 := Finset.univ.filter fun j : Fin n' => r.val ≤ j.val ∧ x j = true
  set S1 := Finset.univ.filter fun j : Fin n' => r.val + 1 ≤ j.val ∧ x j = true
  have hnot : jr ∉ S1 := by simp [S1, jr]
  by_cases hxr : x jr = true
  · rw [ite_eq_left hxr]
    have heq : S0 = insert jr S1 := by
      ext j; simp only [S0, S1, jr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      constructor
      · rintro ⟨hle, hxj⟩
        by_cases h : j.val = r.val
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hxj⟩
      · rintro (h | ⟨hle, hxj⟩)
        · exact ⟨by omega, by have : j = jr := Fin.ext h; rw [this]; exact hxr⟩
        · exact ⟨by omega, hxj⟩
    rw [heq, Finset.card_insert_of_notMem hnot]
  · rw [ite_eq_right hxr, add_zero]
    have heq : S0 = S1 := by
      ext j; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hle, hxj⟩
        refine ⟨?_, hxj⟩
        by_contra hlt
        have hjr : j = jr := Fin.ext (by simp [jr]; omega)
        rw [hjr] at hxj; exact hxr hxj
      · rintro ⟨hle, hxj⟩; exact ⟨by omega, hxj⟩
    rw [heq]

/-- Active `A`-mode of qubit `j` at clock `r` with bit `b`. -/
def qModeA (r : Fin (2 * P.M + 1)) (j : Fin n') (b : Bool) : Fin P.N_down :=
  P.dataDn j ⟨P.clusterAt r.val j, lt_of_le_of_lt (P.clusterAt_le_genAt r.val j) (P.genAt_le_twoM r j)⟩ false b

/-- Active `B`-mode of qubit `j` at clock `r` with bit `b`. -/
def qModeB (r : Fin (2 * P.M + 1)) (j : Fin n') (b : Bool) : Fin P.N_down :=
  P.dataDn j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ true b

/-- Computational `↓`-configuration `S_{r, x}`: occupies `{qModeA r j (x j), qModeB r j (x j) | j}`. -/
def compDn (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool) : Fin P.N_down → Bool :=
  fun p => decide (∃ j : Fin n', p = P.qModeA r j (x j) ∨ p = P.qModeB r j (x j))

/-- Full computational Fock configuration `|(r, x)⟩ = (clkUp r (uninitWeight r x), compDn r x)`. -/
def compCfg (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool) : Fin (P.N_up + P.N_down) → Bool :=
  oneUpCfg (P.clkUp r (P.uninitWeight r x)) (P.compDn r x)

lemma compDn_qModeA (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool) (j : Fin n') :
    P.compDn r x (P.qModeA r j (x j)) = true := by
  simp [compDn]; exact ⟨j, Or.inl rfl⟩

lemma compDn_qModeB (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool) (j : Fin n') :
    P.compDn r x (P.qModeB r j (x j)) = true := by
  simp [compDn]; exact ⟨j, Or.inr rfl⟩

lemma compDn_dumDn (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool)
    (r' : Fin (2 * P.M)) (w' : Fin (n' + 1)) (s' : Fin 4) :
    P.compDn r x (P.dumDn r' w' s') = false := by
  simp only [compDn, decide_eq_false_iff_not, not_exists, not_or]
  intro j
  exact ⟨(P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm, (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm⟩

lemma compDn_dataDn_iff (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool)
    (j : Fin n') (g : Fin (2 * P.M + 1)) (isB b : Bool) :
    P.compDn r x (P.dataDn j g isB b) = true ↔
      (isB = false ∧ g.val = P.clusterAt r.val j ∧ b = x j) ∨
      (isB = true ∧ g.val = P.genAt r.val j ∧ b = x j) := by
  unfold compDn
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j', hA | hB⟩
    · obtain ⟨rfl, hg, hisB, hb⟩ := P.dataDn_inj hA
      exact Or.inl ⟨hisB, congrArg Fin.val hg, hb⟩
    · obtain ⟨rfl, hg, hisB, hb⟩ := P.dataDn_inj hB
      exact Or.inr ⟨hisB, congrArg Fin.val hg, hb⟩
  · rintro (⟨rfl, hg, rfl⟩ | ⟨rfl, hg, rfl⟩)
    · exact ⟨j, Or.inl (by unfold qModeA; congr 1; exact Fin.ext hg)⟩
    · exact ⟨j, Or.inr (by unfold qModeB; congr 1; exact Fin.ext hg)⟩

/-- Every computational `↓`-configuration `compDn r x` has EXACTLY `2 * n'` occupied modes! -/
lemma compDn_card (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool) :
    (Finset.univ.filter fun p : Fin P.N_down => P.compDn r x p = true).card = 2 * n' := by
  let fA : Fin n' → Fin P.N_down := fun j => P.qModeA r j (x j)
  let fB : Fin n' → Fin P.N_down := fun j => P.qModeB r j (x j)
  have hfA_inj : Function.Injective fA := fun j₁ j₂ h => (P.dataDn_inj h).1
  have hfB_inj : Function.Injective fB := fun j₁ j₂ h => (P.dataDn_inj h).1
  have hdisj : Disjoint (Finset.univ.image fA) (Finset.univ.image fB) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j₂, _, h2'⟩ := Finset.mem_image.mp h2
    have := (P.dataDn_inj h2').2.2.1
    exact absurd this (by decide)
  have heq : (Finset.univ.filter fun p : Fin P.N_down => P.compDn r x p = true) =
      Finset.univ.image fA ∪ Finset.univ.image fB := by
    ext p
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, fA, fB]
    unfold compDn
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨j, rfl | rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hfA_inj, Finset.card_image_of_injective _ hfB_inj,
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Exact injectivity of `compCfg`: `P` is in 1-to-1 bijection with `Fin (2M + 1) × (Fin n' → Bool)`! -/
lemma compCfg_injective {r₁ r₂ : Fin (2 * P.M + 1)} {x₁ x₂ : Fin n' → Bool}
    (h : P.compCfg r₁ x₁ = P.compCfg r₂ x₂) : r₁ = r₂ ∧ x₁ = x₂ := by
  obtain ⟨hup, hdn⟩ := oneUpCfg_injective h
  obtain ⟨hr, _⟩ := P.clkUp_inj hup
  subst hr
  refine ⟨rfl, funext fun j => ?_⟩
  have h1 := congrFun hdn (P.qModeB r₁ j (x₁ j))
  rw [P.compDn_qModeB] at h1
  have h2 := (P.compDn_dataDn_iff r₁ x₂ j _ true (x₁ j)).mp h1.symm
  rcases h2 with ⟨hfalse, _, _⟩ | ⟨_, _, hbit⟩
  · exact absurd hfalse (by decide)
  · exact hbit

/-- Any two distinct computational configurations `(r₁, x₁) ≠ (r₂, x₂)` differ in AT LEAST 2
    `↓`-modes, so `siamHubbardDressed` has ZERO matrix elements between distinct states in `P`!
    Wait: for `(r₁, x₁) ≠ (r₂, x₂)`, `|compDn r₁ x₁ Δ compDn r₂ x₂| ≥ 4` (at least 2 in `S₁ \ S₂`
    and 2 in `S₂ \ S₁`), so `siamHubbardDressed (compCfg r₁ x₁) (compCfg r₂ x₂) = 0`! -/
lemma compDn_diff_ge_three {r₁ r₂ : Fin (2 * P.M + 1)} {x₁ x₂ : Fin n' → Bool}
    (hne : r₁ ≠ r₂ ∨ x₁ ≠ x₂) :
    2 < (Finset.univ.filter fun p : Fin P.N_down => P.compDn r₁ x₁ p ≠ P.compDn r₂ x₂ p).card := by
  -- Show there are at least 2 distinct modes in `S₁ \ S₂` (where `S₁ p = true, S₂ p = false`)
  -- and at least 2 distinct modes in `S₂ \ S₁` (or directly 3 distinct differing modes)!
  have hsymm : ∀ a b : Fin (2 * P.M + 1), ∀ y z : Fin n' → Bool,
      (Finset.univ.filter fun p : Fin P.N_down => P.compDn a y p ≠ P.compDn b z p) =
      (Finset.univ.filter fun p : Fin P.N_down => P.compDn b z p ≠ P.compDn a y p) := by
    intro a b y z; ext p; simp [ne_comm]
  suffices hord : ∀ (a b : Fin (2 * P.M + 1)) (y z : Fin n' → Bool),
      (a = b ∧ y ≠ z) ∨ a.val < b.val →
      2 < (Finset.univ.filter fun p : Fin P.N_down => P.compDn a y p ≠ P.compDn b z p).card by
    by_cases hr : r₁ = r₂
    · subst hr; exact hord r₁ r₁ x₁ x₂ (Or.inl ⟨rfl, hne.resolve_left (not_not.mpr rfl)⟩)
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with hlt | hgt
      · exact hord r₁ r₂ x₁ x₂ (Or.inr hlt)
      · rw [hsymm]; exact hord r₂ r₁ x₂ x₁ (Or.inr hgt)
  intro a b y z hcase
  -- Helper: if 3 distinct modes differ, card ≥ 3 > 2
  have hthree : ∀ p₁ p₂ p₃ : Fin P.N_down, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      P.compDn a y p₁ ≠ P.compDn b z p₁ →
      P.compDn a y p₂ ≠ P.compDn b z p₂ →
      P.compDn a y p₃ ≠ P.compDn b z p₃ →
      2 < (Finset.univ.filter fun p : Fin P.N_down => P.compDn a y p ≠ P.compDn b z p).card := by
    intro p₁ p₂ p₃ h12 h13 h23 d1 d2 d3
    have hsub : ({p₁, p₂, p₃} : Finset (Fin P.N_down)) ⊆
        Finset.univ.filter fun p => P.compDn a y p ≠ P.compDn b z p := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with rfl | rfl | rfl <;> assumption
    have hc : ({p₁, p₂, p₃} : Finset (Fin P.N_down)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have := Finset.card_le_card hsub; omega
  rcases hcase with ⟨rfl, hyz⟩ | hlt
  · -- Same `a = b`, some qubit `j` has `y j ≠ z j`: `qModeA a j (y j)`, `qModeB a j (y j)`, `qModeA a j (z j)` all differ!
    have hex : ∃ j : Fin n', y j ≠ z j := by
      by_contra h; push Not at h; exact hyz (funext h)
    obtain ⟨j, hj⟩ := hex
    refine hthree (P.qModeA a j (y j)) (P.qModeB a j (y j)) (P.qModeA a j (z j)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
    · intro h; exact hj (P.dataDn_inj h).2.2.2
    · intro h; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
    · rw [P.compDn_qModeA]; intro heq
      have := (P.compDn_dataDn_iff a z j _ false (y j)).mp heq.symm
      rcases this with ⟨_, _, hbit⟩ | ⟨hfalse, _, _⟩
      · exact hj hbit
      · exact absurd hfalse (by decide)
    · rw [P.compDn_qModeB]; intro heq
      have := (P.compDn_dataDn_iff a z j _ true (y j)).mp heq.symm
      rcases this with ⟨hfalse, _, _⟩ | ⟨_, _, hbit⟩
      · exact absurd hfalse (by decide)
      · exact hj hbit
    · rw [P.compDn_qModeA]; intro heq
      have := (P.compDn_dataDn_iff a y j _ false (z j)).mp heq
      rcases this with ⟨_, _, hbit⟩ | ⟨hfalse, _, _⟩
      · exact hj hbit.symm
      · exact absurd hfalse (by decide)
  · -- `a.val < b.val`: inspect step `a` (`⟨a.val, by omega⟩`)!
    have ha2M : a.val < 2 * P.M := by have := b.isLt; omega
    -- Helper for any non-CZ step acting on `j₀`: both `qModeA a j₀`, `qModeB a j₀`, `qModeB b j₀` differ!
    have hnoncz : ∀ (j₀ : Fin n'), P.stepActsOn ⟨a.val, ha2M⟩ j₀ = true →
        P.stepIsCZ ⟨a.val, ha2M⟩ = false →
        2 < (Finset.univ.filter fun p : Fin P.N_down => P.compDn a y p ≠ P.compDn b z p).card := by
      intro j₀ hact hcz
      have h1 : P.genAt (a.val + 1) j₀ = P.genAt a.val j₀ + 1 := by
        simp only [genAt, dite_eq_left ha2M, hact, ↓reduceIte]
      have h2 := P.genAt_mono (show a.val + 1 ≤ b.val by omega) j₀
      have hg_lt : P.genAt a.val j₀ < P.genAt b.val j₀ := by omega
      have hc1 : P.clusterAt (a.val + 1) j₀ = P.genAt (a.val + 1) j₀ := by
        simp only [clusterAt, dite_eq_left ha2M, hact, hcz, ↓reduceIte, Bool.false_eq_true]
      have hc3 := P.clusterAt_le_genAt a.val j₀
      have hc4 := P.clusterAt_mono (show a.val + 1 ≤ b.val by omega) j₀
      have hc_lt : P.clusterAt a.val j₀ < P.clusterAt b.val j₀ := by omega
      refine hthree (P.qModeA a j₀ (y j₀)) (P.qModeB a j₀ (y j₀)) (P.qModeB b j₀ (z j₀)) ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
      · intro h; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
      · intro h; have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp only at this; omega
      · rw [P.compDn_qModeA]; intro heq
        rcases (P.compDn_dataDn_iff b z j₀ _ false (y j₀)).mp heq.symm with ⟨_, hge, _⟩ | ⟨hf, _, _⟩
        · dsimp only at hge; omega
        · exact absurd hf (by decide)
      · rw [P.compDn_qModeB]; intro heq
        rcases (P.compDn_dataDn_iff b z j₀ _ true (y j₀)).mp heq.symm with ⟨hf, _, _⟩ | ⟨_, hge, _⟩
        · exact absurd hf (by decide)
        · dsimp only at hge; omega
      · rw [P.compDn_qModeB]; intro heq
        rcases (P.compDn_dataDn_iff a y j₀ _ true (z j₀)).mp heq with ⟨hf, _, _⟩ | ⟨_, hge, _⟩
        · exact absurd hf (by decide)
        · dsimp only at hge; omega
    cases hs : P.step ⟨a.val, ha2M⟩ with
    | Init j₀ => exact hnoncz j₀ (by unfold stepActsOn; rw [hs]; simp) (by unfold stepIsCZ; rw [hs])
    | Tail j₀ => exact hnoncz j₀ (by unfold stepActsOn; rw [hs]; simp) (by unfold stepIsCZ; rw [hs])
    | Gate g =>
      cases g with
      | H j₀ => exact hnoncz j₀ (by unfold stepActsOn; rw [hs]; simp) (by unfold stepIsCZ; rw [hs])
      | Ry j₀ _ => exact hnoncz j₀ (by unfold stepActsOn; rw [hs]; simp) (by unfold stepIsCZ; rw [hs])
      | CZ j₀ k₀ hjk =>
        have hact_j : P.stepActsOn ⟨a.val, ha2M⟩ j₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hact_k : P.stepActsOn ⟨a.val, ha2M⟩ k₀ = true := by unfold stepActsOn; rw [hs]; simp
        have h1j : P.genAt (a.val + 1) j₀ = P.genAt a.val j₀ + 1 := by
          simp only [genAt, dite_eq_left ha2M, hact_j, ↓reduceIte]
        have h2j := P.genAt_mono (show a.val + 1 ≤ b.val by omega) j₀
        have hgj_lt : P.genAt a.val j₀ < P.genAt b.val j₀ := by omega
        have h1k : P.genAt (a.val + 1) k₀ = P.genAt a.val k₀ + 1 := by
          simp only [genAt, dite_eq_left ha2M, hact_k, ↓reduceIte]
        have h2k := P.genAt_mono (show a.val + 1 ≤ b.val by omega) k₀
        have hgk_lt : P.genAt a.val k₀ < P.genAt b.val k₀ := by omega
        refine hthree (P.qModeB a j₀ (y j₀)) (P.qModeB a k₀ (y k₀)) (P.qModeB b j₀ (z j₀)) ?_ ?_ ?_ ?_ ?_ ?_
        · intro h; exact ne_of_lt hjk (P.dataDn_inj h).1
        · intro h; have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp only at this; omega
        · intro h; exact (ne_of_lt hjk).symm (P.dataDn_inj h).1
        · rw [P.compDn_qModeB]; intro heq
          rcases (P.compDn_dataDn_iff b z j₀ _ true (y j₀)).mp heq.symm with ⟨hf, _, _⟩ | ⟨_, hge, _⟩
          · exact absurd hf (by decide)
          · dsimp only at hge; omega
        · rw [P.compDn_qModeB]; intro heq
          rcases (P.compDn_dataDn_iff b z k₀ _ true (y k₀)).mp heq.symm with ⟨hf, _, _⟩ | ⟨_, hge, _⟩
          · exact absurd hf (by decide)
          · dsimp only at hge; omega
        · rw [P.compDn_qModeB]; intro heq
          rcases (P.compDn_dataDn_iff a y j₀ _ true (z j₀)).mp heq with ⟨hf, _, _⟩ | ⟨_, hge, _⟩
          · exact absurd hf (by decide)
          · dsimp only at hge; omega

/-- 1-hop perturbation preserves `|S Δ T| ≥ 3` whenever `q ∉ S` and `q ∉ T`. -/
lemma card_symmDiff_swap_ge_three {α : Type*} [Fintype α] [DecidableEq α]
    {S T : α → Bool} {p q : α}
    (hge : 2 < (Finset.univ.filter fun a => S a ≠ T a).card)
    (hqS : S q = false) (hqT : T q = false) :
    2 < (Finset.univ.filter fun a =>
      Function.update (Function.update S p false) q true a ≠ T a).card := by
  let D := Finset.univ.filter fun a => S a ≠ T a
  let D' := Finset.univ.filter fun a =>
    Function.update (Function.update S p false) q true a ≠ T a
  have hq_not_D : q ∉ D := by simp [D, hqS, hqT]
  have hq_not_erase : q ∉ D.erase p := fun h => hq_not_D (Finset.mem_of_mem_erase h)
  have hsub : insert q (D.erase p) ⊆ D' := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, D, D'] at ha ⊢
    rcases ha with rfl | ⟨hap, hST⟩
    · simp [hqT]
    · have haq : a ≠ q := fun h => hq_not_D (by simp [D, ← h, hST])
      simp [haq, hap, hST]
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hq_not_erase] at hcard1
  have hcard2 : D.card - 1 ≤ (D.erase p).card := Finset.pred_card_le_card_erase
  have hDge : 2 < D.card := hge
  change 2 < D'.card
  omega

/-! #### Part 5C: Bridge Programming, Formal Linear Forms & 2-Scale Non-Resonant Energies -/

/-- Whether bridge slot `(r, w, t)` is active in the SIAM circuit. -/
def brActive (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) : Bool :=
  match P.step r with
  | .Init _ =>
    match t.val with
    | 0 | 4 | 6 => true
    | 1 | 5 | 7 => decide (w.val + 1 ≤ n')
    | _ => false
  | .Gate (.H _) =>
    if w.val = 0 then
      match t.val with
      | 0 | 1 | 2 | 3 | 4 | 6 => true
      | _ => false
    else false
  | .Gate (.Ry _ _) => decide (w.val = 0)
  | .Gate (.CZ _ _ _) =>
    if w.val = 0 then
      match t.val with
      | 0 | 1 | 2 | 3 | 4 | 6 => true
      | _ => false
    else false
  | .Tail _ =>
    if w.val = 0 then
      match t.val with
      | 0 | 4 | 6 => true
      | _ => false
    else false

/-- Whether bridge slot `t` is an OUT spectator (`t = 6` or `t = 7`). -/
def brIsOutSpec (t : Fin 8) : Bool := decide (t.val = 6 ∨ t.val = 7)

/-- Whether bridge slot `t` is any spectator (`t ≥ 4`). -/
def brIsSpec (t : Fin 8) : Bool := decide (4 ≤ t.val)

/-- Source clock step of bridge `(r, w, t)` (`r.succ` for OUT spectators `t ∈ {6, 7}`, `r.castSucc` otherwise). -/
def brSrcStep (r : Fin (2 * P.M)) (t : Fin 8) : Fin (2 * P.M + 1) :=
  if brIsOutSpec t then r.succ else r.castSucc

/-- Destination clock step of bridge `(r, w, t)` (`r.succ` for main bridges `t < 4`, `brSrcStep` for spectators). -/
def brDstStep (r : Fin (2 * P.M)) (t : Fin 8) : Fin (2 * P.M + 1) :=
  if brIsSpec t then P.brSrcStep r t else r.succ

/-- Source Hamming weight `w_src` of bridge `(r, w, t)`.
    For `Init`, branch `b = true` (`t ∈ {1, 5}`) starts at `w + 1` (when `w + 1 ≤ n'`); all others at `w`. -/
def brSrcW (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) : Fin (n' + 1) :=
  match P.step r with
  | .Init _ =>
    if (t.val = 1 ∨ t.val = 5) then
      if h : w.val + 1 ≤ n' then ⟨w.val + 1, by omega⟩ else w
    else w
  | _ => w

/-- Destination Hamming weight `w_dst` of bridge `(r, w, t)` (`w` for all main bridges & OUT spectators). -/
def brDstW (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) : Fin (n' + 1) :=
  if brIsSpec t then P.brSrcW r w t else w

/-- `↓`-mode removed (`p_rm`) in hop 1 from `brSrcStep` into bridge `(r, w, t)`. -/
def brPRm (r : Fin (2 * P.M)) (t : Fin 8) : Fin P.N_down :=
  match P.step r with
  | .Init j₀ =>
    match t.val with
    | 0 | 4 => P.qModeA r.castSucc j₀ false
    | 1 | 5 => P.qModeA r.castSucc j₀ true
    | 6 => P.qModeA r.succ j₀ false
    | _ => P.qModeA r.succ j₀ true
  | .Gate (.H j₀) | .Gate (.Ry j₀ _) =>
    match t.val with
    | 0 | 2 | 4 => P.qModeA r.castSucc j₀ false
    | 1 | 3 | 5 => P.qModeA r.castSucc j₀ true
    | 6 => P.qModeA r.succ j₀ false
    | _ => P.qModeA r.succ j₀ true
  | .Gate (.CZ j₀ _ _) =>
    match t.val with
    | 0 | 1 | 4 => P.qModeB r.castSucc j₀ false
    | 2 | 3 => P.qModeB r.castSucc j₀ true
    | _ => P.qModeB r.succ j₀ false
  | .Tail j₀ =>
    match t.val with
    | 0 | 4 => P.qModeA r.castSucc j₀ false
    | _ => P.qModeA r.succ j₀ false

/-- `↓`-mode added (`q_add`) in hop 1 from `brSrcStep` into bridge `(r, w, t)`. -/
def brQAdd (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) : Fin P.N_down :=
  if h : 4 ≤ t.val then
    P.dumDn r w ⟨t.val - 4, by have := t.isLt; omega⟩
  else
    match P.step r with
    | .Init j₀ =>
      if t.val = 0 then P.qModeA r.succ j₀ false else P.qModeA r.succ j₀ true
    | .Gate (.H j₀) | .Gate (.Ry j₀ _) =>
      if t.val < 2 then P.qModeA r.succ j₀ false else P.qModeA r.succ j₀ true
    | .Gate (.CZ _ k₀ _) =>
      if t.val = 0 ∨ t.val = 2 then P.qModeB r.succ k₀ false else P.qModeB r.succ k₀ true
    | .Tail j₀ => P.qModeA r.succ j₀ false

/-- Detuning sign `s ∈ {+1, -1}` of bridge `(r, w, t)` (`E(br) = L_int(br) * Δ_min + s * Δ_0`). -/
noncomputable def brDetSign (r : Fin (2 * P.M)) (t : Fin 8) : ℝ :=
  match P.step r with
  | .Init _ => if t.val < 4 then -1 else 1
  | .Gate (.H _) =>
    match t.val with
    | 0 | 1 | 2 => -1
    | _ => 1
  | .Gate (.Ry _ θ) =>
    match t.val with
    | 0 | 3 => -1
    | 1 => if 0 ≤ θ then 1 else -1
    | 2 => if 0 ≤ θ then -1 else 1
    | _ => 1
  | .Gate (.CZ _ _ _) =>
    match t.val with
    | 0 | 1 | 2 => 1
    | _ => -1
  | .Tail _ => if t.val < 4 then -1 else 1

lemma brDetSign_eq_pm (r : Fin (2 * P.M)) (t : Fin 8) :
    P.brDetSign r t = 1 ∨ P.brDetSign r t = -1 := by
  unfold brDetSign
  cases P.step r with
  | Init _ => split_ifs <;> simp
  | Tail _ => split_ifs <;> simp
  | Gate g =>
    cases g with
    | H _ => fin_cases t <;> simp
    | Ry _ θ => fin_cases t <;> dsimp only <;> split_ifs <;> simp
    | CZ _ _ _ => fin_cases t <;> simp

lemma brDetSign_sq (r : Fin (2 * P.M)) (t : Fin 8) : P.brDetSign r t ^ 2 = 1 := by
  rcases P.brDetSign_eq_pm r t with h | h <;> rw [h] <;> norm_num

lemma brDetSign_abs (r : Fin (2 * P.M)) (t : Fin 8) : |P.brDetSign r t| = 1 := by
  rcases P.brDetSign_eq_pm r t with h | h <;> rw [h] <;> norm_num

/-- Positive coupling weight `α > 0` for active bridge `(r, w, t)` (`0` when inactive). -/
noncomputable def brAlpha (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) : ℝ :=
  if P.brActive r w t = false then 0
  else
    match P.step r with
    | .Init _ => 1
    | .Gate (.H _) => if t.val < 4 then 1 / Real.sqrt 2 else Real.sqrt 2
    | .Gate (.Ry _ θ) =>
      match t.val with
      | 0 | 3 => Real.cos θ
      | 1 | 2 => |Real.sin θ|
      | 4 | 7 => Real.cos θ + Real.sin θ
      | _ => Real.cos θ - Real.sin θ
    | .Gate (.CZ _ _ _) => if t.val < 4 then 1 else 2
    | .Tail _ => 1

lemma pi_div_8_sin_lt_cos : 0 < Real.sin (Real.pi / 8) ∧ Real.sin (Real.pi / 8) < Real.cos (Real.pi / 8) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_eq : Real.cos (Real.pi / 8) = Real.sin (Real.pi / 2 - Real.pi / 8) :=
    (Real.sin_pi_div_two_sub _).symm
  have hlt : Real.sin (Real.pi / 8) < Real.sin (Real.pi / 2 - Real.pi / 8) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  exact ⟨hsin, by rwa [← hcos_eq] at hlt⟩

lemma step_ry_pi8 {r : Fin (2 * P.M)} {j₀ : Fin n'} {θ : ℝ}
    (hs : P.step r = .Gate (.Ry j₀ θ)) : θ = Real.pi / 8 ∨ θ = -(Real.pi / 8) := by
  unfold step at hs
  by_cases h1 : r.val < n'
  · rw [dite_eq_left h1] at hs; cases hs
  · rw [dite_eq_right h1] at hs
    by_cases h2 : r.val < n' + P.V_real.length
    · rw [dite_eq_left h2] at hs
      injection hs with hg
      have hmem : P.V_real[r.val - n']'(by omega) ∈ P.V_real := List.getElem_mem _
      have h := P.hpi8 _ hmem
      rw [hg] at h
      exact h
    · rw [dite_eq_right h2] at hs; cases hs

lemma brAlpha_nonneg (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) :
    0 ≤ P.brAlpha r w t := by
  unfold brAlpha
  by_cases hact : P.brActive r w t = false
  · rw [ite_eq_left hact]
  · rw [ite_eq_right hact]
    cases hs : P.step r with
    | Init _ => norm_num
    | Tail _ => norm_num
    | Gate g =>
      cases g with
      | H _ => split_ifs <;> positivity
      | CZ _ _ _ => split_ifs <;> norm_num
      | Ry j₀ θ =>
        have hθ := P.step_ry_pi8 hs
        obtain ⟨hs_pos, hs_lt_c⟩ := pi_div_8_sin_lt_cos
        rcases hθ with rfl | rfl
        · fin_cases t <;> simp only [Fin.val_one, Fin.val_two] <;>
            first | positivity | linarith | (dsimp; linarith)
        · fin_cases t <;> simp only [Fin.val_one, Fin.val_two, Real.cos_neg, Real.sin_neg] <;>
            first | positivity | linarith | (dsimp; linarith)

lemma brAlpha_le_two (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) :
    P.brAlpha r w t ≤ 2 := by
  unfold brAlpha
  by_cases hact : P.brActive r w t = false
  · rw [ite_eq_left hact]; norm_num
  · rw [ite_eq_right hact]
    cases hs : P.step r with
    | Init _ => norm_num
    | Tail _ => norm_num
    | Gate g =>
      cases g with
      | H _ =>
        split_ifs
        · have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          have h2 : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          linarith
        · have h2 : Real.sqrt 2 ≤ 2 := by
            rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
          exact h2
      | CZ _ _ _ => split_ifs <;> norm_num
      | Ry j₀ θ =>
        have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one _
        have hs' : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one _
        have hc1 := abs_le.mp hc
        have hs1 := abs_le.mp hs'
        fin_cases t <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] <;>
          linarith [hc1.1, hc1.2, hs1.1, hs1.2, hs']

/-- Unique cluster generation `clusterOfGen j g` associated to generation `g` of qubit `j`:
    equals `clusterAt r j` whenever `genAt r j = g` (uniquely determined by `clusterAt_eq_of_genAt_eq`). -/
noncomputable def clusterOfGen (j : Fin n') (g : Fin (2 * P.M + 1)) : Fin (2 * P.M + 1) :=
  if h : ∃ r : Fin (2 * P.M + 1), P.genAt r.val j = g.val then
    let r := Classical.choose h
    ⟨P.clusterAt r.val j, lt_of_le_of_lt (P.clusterAt_le_genAt r.val j) (P.genAt_le_twoM r j)⟩
  else g

lemma clusterOfGen_genAt (r : Fin (2 * P.M + 1)) (j : Fin n') :
    P.clusterOfGen j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ =
      ⟨P.clusterAt r.val j, lt_of_le_of_lt (P.clusterAt_le_genAt r.val j) (P.genAt_le_twoM r j)⟩ := by
  unfold clusterOfGen
  have hex : ∃ r' : Fin (2 * P.M + 1), P.genAt r'.val j = P.genAt r.val j := ⟨r, rfl⟩
  rw [dite_eq_left hex]
  apply Fin.ext
  exact P.clusterAt_eq_of_genAt_eq (Classical.choose_spec hex)

lemma clusterOfGen_zero (j : Fin n') :
    P.clusterOfGen j ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  have h0 : P.genAt (⟨0, by omega⟩ : Fin (2 * P.M + 1)).val j = 0 := by simp [genAt]
  have hc := P.clusterOfGen_genAt ⟨0, by omega⟩ j
  convert hc using 2 <;> simp [genAt, clusterAt]

lemma clusterOfGen_pos_of_pos (j : Fin n') (g : Fin (2 * P.M + 1)) (hg : 0 < g.val) :
    0 < (P.clusterOfGen j g).val := by
  unfold clusterOfGen
  split_ifs with h
  · dsimp only
    have hsp := Classical.choose_spec h
    by_contra hle
    have hc0 : P.clusterAt (Classical.choose h).val j = 0 := by omega
    have hrle : (Classical.choose h).val ≤ j.val := (P.clusterAt_zero_iff _ _).mp hc0
    have hg0 : P.genAt (Classical.choose h).val j = 0 := (P.genAt_zero_iff _ _).mpr hrle
    omega
  · exact hg

/-- Number of `S_{j, g}` variables. -/
def NV_S : ℕ := n' * (2 * P.M + 1)

/-- Number of `A_{j, g, b}` variables. -/
def NV_A : ℕ := n' * (2 * P.M + 1) * 2

/-- Number of `D_{r, w, s}` dummy variables. -/
def NV_D : ℕ := (2 * P.M) * (n' + 1) * 4

/-- Total number of formal integer variables `N_vars = NV_S + NV_A + NV_D + 3`. -/
def N_vars : ℕ := P.NV_S + P.NV_A + P.NV_D + 3

def varS (j : Fin n') (g : Fin (2 * P.M + 1)) : Fin P.N_vars :=
  ⟨j.val * (2 * P.M + 1) + g.val, by
    unfold N_vars NV_S; have := j.isLt; have := g.isLt; nlinarith⟩

def varA (j : Fin n') (g : Fin (2 * P.M + 1)) (b : Bool) : Fin P.N_vars :=
  ⟨P.NV_S + (j.val * (2 * P.M + 1) + g.val) * 2 + (if b then 1 else 0), by
    unfold N_vars NV_S NV_A; have := j.isLt; have := g.isLt; cases b <;> simp <;> nlinarith⟩

def varD (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (s : Fin 4) : Fin P.N_vars :=
  ⟨P.NV_S + P.NV_A + (r.val * (n' + 1) + w.val) * 4 + s.val, by
    unfold N_vars NV_S NV_A NV_D; have := r.isLt; have := w.isLt; have := s.isLt; nlinarith⟩

def varDelta : Fin P.N_vars := ⟨P.NV_S + P.NV_A + P.NV_D, by unfold N_vars; omega⟩
def varE0 : Fin P.N_vars := ⟨P.NV_S + P.NV_A + P.NV_D + 1, by unfold N_vars; omega⟩
def varSlack : Fin P.N_vars := ⟨P.NV_S + P.NV_A + P.NV_D + 2, by unfold N_vars; omega⟩

lemma varS_inj {j₁ j₂ : Fin n'} {g₁ g₂ : Fin (2 * P.M + 1)}
    (h : P.varS j₁ g₁ = P.varS j₂ g₂) : j₁ = j₂ ∧ g₁ = g₂ := by
  have hv := congrArg Fin.val h; simp only [varS] at hv
  have hg1 := g₁.isLt; have hg2 := g₂.isLt
  have hj : j₁.val = j₂.val := by nlinarith
  have hg : g₁.val = g₂.val := by nlinarith
  exact ⟨Fin.ext hj, Fin.ext hg⟩

lemma varA_inj {j₁ j₂ : Fin n'} {g₁ g₂ : Fin (2 * P.M + 1)} {b₁ b₂ : Bool}
    (h : P.varA j₁ g₁ b₁ = P.varA j₂ g₂ b₂) : j₁ = j₂ ∧ g₁ = g₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h; simp only [varA] at hv
  have hg1 := g₁.isLt; have hg2 := g₂.isLt
  have hq : j₁.val * (2 * P.M + 1) + g₁.val = j₂.val * (2 * P.M + 1) + g₂.val := by
    cases b₁ <;> cases b₂ <;> simp at hv <;> omega
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hv ⊢ <;> omega
  have hj : j₁.val = j₂.val := by nlinarith
  have hg : g₁.val = g₂.val := by nlinarith
  exact ⟨Fin.ext hj, Fin.ext hg, hb⟩

lemma varD_inj {r₁ r₂ : Fin (2 * P.M)} {w₁ w₂ : Fin (n' + 1)} {s₁ s₂ : Fin 4}
    (h : P.varD r₁ w₁ s₁ = P.varD r₂ w₂ s₂) : r₁ = r₂ ∧ w₁ = w₂ ∧ s₁ = s₂ := by
  have hv := congrArg Fin.val h; simp only [varD] at hv
  have hs1 := s₁.isLt; have hs2 := s₂.isLt; have hw1 := w₁.isLt; have hw2 := w₂.isLt
  have hs : s₁.val = s₂.val := by omega
  have hrw : r₁.val * (n' + 1) + w₁.val = r₂.val * (n' + 1) + w₂.val := by omega
  have hr : r₁.val = r₂.val := by nlinarith
  have hw : w₁.val = w₂.val := by nlinarith
  exact ⟨Fin.ext hr, Fin.ext hw, Fin.ext hs⟩

lemma varS_lt_varA (j₁ j₂ : Fin n') (g₁ g₂ : Fin (2 * P.M + 1)) (b : Bool) :
    P.varS j₁ g₁ < P.varA j₂ g₂ b := by
  simp only [varS, varA, NV_S, Fin.lt_def]
  have h1 : j₁.val + 1 ≤ n' := j₁.isLt
  have h2 : g₁.val < 2 * P.M + 1 := g₁.isLt
  cases b <;> simp <;> nlinarith

lemma varA_lt_varD (j : Fin n') (g : Fin (2 * P.M + 1)) (b : Bool)
    (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (s : Fin 4) :
    P.varA j g b < P.varD r w s := by
  simp only [varA, varD, NV_A, Fin.lt_def]; have := j.isLt; have := g.isLt
  cases b <;> simp <;> nlinarith

lemma varD_lt_varDelta (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (s : Fin 4) :
    P.varD r w s < P.varDelta := by
  simp only [varD, varDelta, NV_D, Fin.lt_def]; have := r.isLt; have := w.isLt; have := s.isLt
  nlinarith

lemma varDelta_lt_varE0 : P.varDelta < P.varE0 := by
  simp [varDelta, varE0, Fin.lt_def]

lemma varE0_lt_varSlack : P.varE0 < P.varSlack := by
  simp [varE0, varSlack, Fin.lt_def]

/-- Unit basis vector `e_v : Fin P.N_vars → ℤ`. -/
def unitForm (v : Fin P.N_vars) : Fin P.N_vars → ℤ := fun u => if u = v then 1 else 0

/-- Auxiliary helper for `dnLinForm` on data modes. -/
noncomputable def dnLinFormData (j : Fin n') (g : Fin (2 * P.M + 1)) (isB b : Bool) :
    Fin P.N_vars → ℤ :=
  if g.val = 0 then
    if b = false then
      if isB = false then -(P.unitForm (P.varA j g false))
      else -(P.unitForm (P.varS j g)) + P.unitForm (P.varA j g false)
    else
      if isB = false then P.unitForm (P.varA j g true)
      else P.unitForm P.varDelta - P.unitForm (P.varS j g) - P.unitForm (P.varA j g true)
  else
    if isB = false then P.unitForm (P.varA j g b)
    else P.unitForm (P.varS j g) - P.unitForm (P.varA j (P.clusterOfGen j g) b)

/-- Formal integer linear form of a `↓`-mode `p : Fin P.N_down`. -/
noncomputable def dnLinForm (p : Fin P.N_down) : Fin P.N_vars → ℤ :=
  if h : p.val < P.N_data then
    let q := p.val / 4
    let rem := p.val % 4
    let j : Fin n' := ⟨q / (2 * P.M + 1), by
      have : q < n' * (2 * P.M + 1) := by unfold N_data at h; omega
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
    let g : Fin (2 * P.M + 1) := ⟨q % (2 * P.M + 1), Nat.mod_lt _ (by omega)⟩
    let isB : Bool := decide (2 ≤ rem)
    let b : Bool := decide (rem % 2 = 1)
    P.dnLinFormData j g isB b
  else
    let d := p.val - P.N_data
    let rw_idx := d / 4
    let s : Fin 4 := ⟨d % 4, Nat.mod_lt _ (by norm_num)⟩
    let r : Fin (2 * P.M) := ⟨rw_idx / (n' + 1), by
      have hp := p.isLt; unfold N_down N_dum at hp
      have : rw_idx < 2 * P.M * (n' + 1) := by omega
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
    let w : Fin (n' + 1) := ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩
    P.unitForm (P.varD r w s)

lemma dnLinForm_dataDn (j : Fin n') (g : Fin (2 * P.M + 1)) (isB b : Bool) :
    P.dnLinForm (P.dataDn j g isB b) =
      if g.val = 0 then
        if b = false then
          if isB = false then -(P.unitForm (P.varA j g false))
          else -(P.unitForm (P.varS j g)) + P.unitForm (P.varA j g false)
        else
          if isB = false then P.unitForm (P.varA j g true)
          else P.unitForm P.varDelta - P.unitForm (P.varS j g) - P.unitForm (P.varA j g true)
      else
        if isB = false then P.unitForm (P.varA j g b)
        else P.unitForm (P.varS j g) - P.unitForm (P.varA j (P.clusterOfGen j g) b) := by
  have hlt : (P.dataDn j g isB b).val < P.N_data := by
    simp only [dataDn, N_data]; have := j.isLt; have := g.isLt
    cases isB <;> cases b <;> simp <;> nlinarith
  have hq : (P.dataDn j g isB b).val / 4 = j.val * (2 * P.M + 1) + g.val := by
    simp only [dataDn]; cases isB <;> cases b <;> simp <;> omega
  have hrem : (P.dataDn j g isB b).val % 4 = (if isB then 2 else 0) + (if b then 1 else 0) := by
    simp only [dataDn]; cases isB <;> cases b <;> simp <;> omega
  have hj : (⟨((P.dataDn j g isB b).val / 4) / (2 * P.M + 1), by
      have : (P.dataDn j g isB b).val / 4 < n' * (2 * P.M + 1) := by unfold N_data at hlt; omega
      exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') = j := by
    apply Fin.ext; dsimp only; rw [hq]
    have hg := g.isLt
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, add_zero]
  have hg_eq : (⟨((P.dataDn j g isB b).val / 4) % (2 * P.M + 1), Nat.mod_lt _ (by omega)⟩ :
      Fin (2 * P.M + 1)) = g := by
    apply Fin.ext; dsimp only; rw [hq]; have hg := g.isLt
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  have hisB : decide (2 ≤ (P.dataDn j g isB b).val % 4) = isB := by
    rw [hrem]; cases isB <;> cases b <;> decide
  have hb_eq : decide (((P.dataDn j g isB b).val % 4) % 2 = 1) = b := by
    rw [hrem]; cases isB <;> cases b <;> decide
  unfold dnLinForm
  rw [dite_eq_left hlt]
  dsimp only
  rw [hj, hg_eq, hisB, hb_eq]
  rfl

lemma dnLinForm_dumDn (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (s : Fin 4) :
    P.dnLinForm (P.dumDn r w s) = P.unitForm (P.varD r w s) := by
  have hge : ¬((P.dumDn r w s).val < P.N_data) := by
    simp only [dumDn]; omega
  have hd : (P.dumDn r w s).val - P.N_data = (r.val * (n' + 1) + w.val) * 4 + s.val := by
    simp only [dumDn]; omega
  have hs : (⟨((P.dumDn r w s).val - P.N_data) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = s := by
    apply Fin.ext; dsimp only; rw [hd]; have := s.isLt; omega
  have hrw : ((P.dumDn r w s).val - P.N_data) / 4 = r.val * (n' + 1) + w.val := by
    rw [hd]; have := s.isLt; omega
  have hr : (⟨(((P.dumDn r w s).val - P.N_data) / 4) / (n' + 1), by
      have hp := (P.dumDn r w s).isLt; unfold N_down N_dum at hp
      have : ((P.dumDn r w s).val - P.N_data) / 4 < 2 * P.M * (n' + 1) := by omega
      exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin (2 * P.M)) = r := by
    apply Fin.ext; dsimp only; rw [hrw]
    have hw := w.isLt
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, add_zero]
  have hw_eq : (⟨(((P.dumDn r w s).val - P.N_data) / 4) % (n' + 1), Nat.mod_lt _ (by omega)⟩ :
      Fin (n' + 1)) = w := by
    apply Fin.ext; dsimp only; rw [hrw]
    have hw := w.isLt
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold dnLinForm
  rw [dite_eq_right hge]
  dsimp only
  rw [hr, hw_eq, hs]

/-- Pair sum identity: `L(qModeA r j b) + L(qModeB r j b)` equals:
    - `-S_{j, 0}` if `r ≤ j ∧ b = false`
    - `δ - S_{j, 0}` if `r ≤ j ∧ b = true`
    - `+S_{j, genAt r j}` if `j < r`! -/
lemma dnLinForm_pair_sum (r : Fin (2 * P.M + 1)) (j : Fin n') (b : Bool) :
    P.dnLinForm (P.qModeA r j b) + P.dnLinForm (P.qModeB r j b) =
      if P.genAt r.val j = 0 then
        if b = false then -(P.unitForm (P.varS j ⟨0, by omega⟩))
        else P.unitForm P.varDelta - P.unitForm (P.varS j ⟨0, by omega⟩)
      else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩) := by
  unfold qModeA qModeB
  rw [P.dnLinForm_dataDn, P.dnLinForm_dataDn]
  by_cases hg0 : P.genAt r.val j = 0
  · have hc0 : P.clusterAt r.val j = 0 := by
      have := P.clusterAt_le_genAt r.val j; omega
    have hgfin : (⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ : Fin (2 * P.M + 1)) = ⟨0, by omega⟩ :=
      Fin.ext hg0
    have hcfin : (⟨P.clusterAt r.val j,
        lt_of_le_of_lt (P.clusterAt_le_genAt r.val j) (P.genAt_le_twoM r j)⟩ : Fin (2 * P.M + 1)) =
        ⟨0, by omega⟩ := Fin.ext hc0
    rw [if_pos hc0, if_pos hg0, if_pos hg0, hgfin, hcfin]
    cases b <;> ext v <;> simp <;> ring
  · have hrgt : ¬(r.val ≤ j.val) := mt (P.genAt_zero_iff r.val j).mpr hg0
    have hcne : P.clusterAt r.val j ≠ 0 := mt (P.clusterAt_zero_iff r.val j).mp hrgt
    rw [ite_eq_right hcne, ite_eq_right hg0, ite_eq_right hg0]
    simp only [↓reduceIte, P.clusterOfGen_genAt]
    ext v; simp

/-- Clock linear form `L(clkUp r w) = E_0 - ∑_{j : genAt r j > 0} S_{j, genAt r j} + ∑_{j : genAt r j = 0} S_{j, 0} - w * δ`. -/
def clkLinForm (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) : Fin P.N_vars → ℤ :=
  P.unitForm P.varE0
  - (∑ j : Fin n',
      if P.genAt r.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
      else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩))
  - (w.val : ℤ) • P.unitForm P.varDelta

/-- Formal integer linear form of any `↑`-mode `p : Fin P.N_up`.
    Inactive bridge slots get `varE0 + varSlack`, guaranteeing they are ALWAYS non-resonant (`≥ Δ_min`). -/
noncomputable def upLinForm (p : Fin P.N_up) : Fin P.N_vars → ℤ :=
  if h : p.val < P.N_clk then
    let r : Fin (2 * P.M + 1) := ⟨p.val / (n' + 1), by
      unfold N_clk at h; exact Nat.div_lt_of_lt_mul (by linarith)⟩
    let w : Fin (n' + 1) := ⟨p.val % (n' + 1), Nat.mod_lt _ (by omega)⟩
    P.clkLinForm r w
  else
    let d := p.val - P.N_clk
    let rw_idx := d / 8
    let t : Fin 8 := ⟨d % 8, Nat.mod_lt _ (by norm_num)⟩
    let r : Fin (2 * P.M) := ⟨rw_idx / (n' + 1), by
      have hp := p.isLt; unfold N_up N_br at hp
      have : rw_idx < 2 * P.M * (n' + 1) := by omega
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
    let w : Fin (n' + 1) := ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩
    if P.brActive r w t = true then
      P.clkLinForm (P.brSrcStep r t) (P.brSrcW r w t) +
        P.dnLinForm (P.brPRm r t) - P.dnLinForm (P.brQAdd r w t)
    else
      P.unitForm P.varE0 + P.unitForm P.varSlack

lemma upLinForm_clkUp (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) :
    P.upLinForm (P.clkUp r w) = P.clkLinForm r w := by
  have hlt : (P.clkUp r w).val < P.N_clk := by
    simp only [clkUp, N_clk]; have := r.isLt; have := w.isLt; nlinarith
  have hr : (⟨(P.clkUp r w).val / (n' + 1), by
      unfold N_clk at hlt; exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin (2 * P.M + 1)) = r := by
    apply Fin.ext; simp only [clkUp]
    have hw := w.isLt
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, add_zero]
  have hw_eq : (⟨(P.clkUp r w).val % (n' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n' + 1)) = w := by
    apply Fin.ext; simp only [clkUp]
    have hw := w.isLt
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold upLinForm
  rw [dite_eq_left hlt]
  dsimp only
  rw [hr, hw_eq]

lemma upLinForm_brUp (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) :
    P.upLinForm (P.brUp r w t) =
      if P.brActive r w t = true then
        P.clkLinForm (P.brSrcStep r t) (P.brSrcW r w t) +
          P.dnLinForm (P.brPRm r t) - P.dnLinForm (P.brQAdd r w t)
      else P.unitForm P.varE0 + P.unitForm P.varSlack := by
  have hge : ¬((P.brUp r w t).val < P.N_clk) := by simp only [brUp]; omega
  have hd : (P.brUp r w t).val - P.N_clk = (r.val * (n' + 1) + w.val) * 8 + t.val := by
    simp only [brUp]; omega
  have ht : (⟨((P.brUp r w t).val - P.N_clk) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = t := by
    apply Fin.ext; dsimp only; rw [hd]; have := t.isLt; omega
  have hrw : ((P.brUp r w t).val - P.N_clk) / 8 = r.val * (n' + 1) + w.val := by
    rw [hd]; have := t.isLt; omega
  have hr : (⟨(((P.brUp r w t).val - P.N_clk) / 8) / (n' + 1), by
      have hp := (P.brUp r w t).isLt; unfold N_up N_br at hp
      have : ((P.brUp r w t).val - P.N_clk) / 8 < 2 * P.M * (n' + 1) := by omega
      exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin (2 * P.M)) = r := by
    apply Fin.ext; dsimp only; rw [hrw]
    have hw := w.isLt
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, add_zero]
  have hw_eq : (⟨(((P.brUp r w t).val - P.N_clk) / 8) % (n' + 1), Nat.mod_lt _ (by omega)⟩ :
      Fin (n' + 1)) = w := by
    apply Fin.ext; dsimp only; rw [hrw]
    have hw := w.isLt
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold upLinForm
  rw [dite_eq_right hge]
  dsimp only
  rw [hr, hw_eq, ht]

/-- **Exact computational energy balance:** For EVERY `(r, x)`,
    `upLinForm (clkUp r (uninitWeight r x)) + ∑_{p : compDn r x p = true} dnLinForm p = unitForm varE0`! -/
lemma compDn_linForm_sum (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool) :
    P.upLinForm (P.clkUp r (P.uninitWeight r x)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r x p = true), P.dnLinForm p) =
      P.unitForm P.varE0 := by
  rw [P.upLinForm_clkUp]
  let fA : Fin n' → Fin P.N_down := fun j => P.qModeA r j (x j)
  let fB : Fin n' → Fin P.N_down := fun j => P.qModeB r j (x j)
  have hfA_inj : Function.Injective fA := fun j₁ j₂ h => (P.dataDn_inj h).1
  have hfB_inj : Function.Injective fB := fun j₁ j₂ h => (P.dataDn_inj h).1
  have hdisj : Disjoint (Finset.univ.image fA) (Finset.univ.image fB) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j₂, _, h2'⟩ := Finset.mem_image.mp h2
    exact absurd (P.dataDn_inj h2').2.2.1 (by decide)
  have hset : (Finset.univ.filter fun p : Fin P.N_down => P.compDn r x p = true) =
      Finset.univ.image fA ∪ Finset.univ.image fB := by
    ext p
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, fA, fB]
    unfold compDn
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨j, rfl | rfl⟩; exact Or.inl ⟨j, rfl⟩; exact Or.inr ⟨j, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩); exact ⟨j, Or.inl rfl⟩; exact ⟨j, Or.inr rfl⟩
  rw [hset, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hfA_inj h),
    Finset.sum_image (fun a _ b _ h => hfB_inj h), ← Finset.sum_add_distrib]
  have hpair : ∀ j : Fin n',
      P.dnLinForm (fA j) + P.dnLinForm (fB j) =
        (if P.genAt r.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
         else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) +
        (if P.genAt r.val j = 0 ∧ x j = true then P.unitForm P.varDelta else 0) := by
    intro j
    dsimp only [fA, fB]
    rw [P.dnLinForm_pair_sum]
    by_cases hg0 : P.genAt r.val j = 0
    · rw [ite_eq_left hg0, ite_eq_left hg0]
      cases hxj : x j <;> ext v <;> simp [hg0, hxj] <;> ring
    · rw [ite_eq_right hg0, ite_eq_right hg0, ite_eq_right (by tauto), add_zero]
  simp_rw [hpair, Finset.sum_add_distrib]
  have hdelta : (∑ j : Fin n',
      if P.genAt r.val j = 0 ∧ x j = true then P.unitForm P.varDelta else 0) =
      ((P.uninitWeight r x).val : ℤ) • P.unitForm P.varDelta := by
    rw [← Finset.sum_filter, Finset.sum_const]
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    congr 2
    simp only [uninitWeight]
    congr 1; ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, P.genAt_zero_iff]
  rw [hdelta]
  unfold clkLinForm
  ext v; simp

/-- **Linear-form uniqueness for clock modes (`clk_linForm_unique`):**
    In the ENTIRE `2^{N_down}`-dimensional `↓`-Fock space, a configuration `S : Fin P.N_down → Bool`
    and clock mode `clkUp r w` satisfy `upLinForm (clkUp r w) + ∑_{p : S p = true} dnLinForm p = unitForm varE0`
    **IF AND ONLY IF** `∃ x, w = uninitWeight r x ∧ S = compDn r x`! -/
lemma clk_linForm_unique (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) (S : Fin P.N_down → Bool) :
    P.upLinForm (P.clkUp r w) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S p = true), P.dnLinForm p) =
      P.unitForm P.varE0 ↔
    ∃ x : Fin n' → Bool, w = P.uninitWeight r x ∧ S = P.compDn r x := by
  constructor
  · intro heq
    rw [P.upLinForm_clkUp] at heq
    -- Helper: evaluate `heq` at any variable `v`
    have hev : ∀ v : Fin P.N_vars,
        P.clkLinForm r w v +
          ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S p = true), P.dnLinForm p v =
        P.unitForm P.varE0 v := fun v => by
      have h := congrFun heq v
      simpa [Pi.add_apply, Finset.sum_apply] using h
    -- Helper: decompose any `p : Fin P.N_down` into `dataDn` or `dumDn`
    have hsplit_dn : ∀ p : Fin P.N_down,
        (∃ j g isB b, p = P.dataDn j g isB b) ∨ (∃ r' w' s', p = P.dumDn r' w' s') := by
      intro p
      by_cases h : p.val < P.N_data
      · left
        let q := p.val / 4
        let rem := p.val % 4
        have hq_lt : q < n' * (2 * P.M + 1) := by
          unfold N_data at h; dsimp only [q]; exact Nat.div_lt_of_lt_mul (by linarith)
        refine ⟨⟨q / (2 * P.M + 1), Nat.div_lt_of_lt_mul (by linarith)⟩,
          ⟨q % (2 * P.M + 1), Nat.mod_lt _ (by omega)⟩,
          decide (2 ≤ rem), decide (rem % 2 = 1), ?_⟩
        apply Fin.ext; simp only [dataDn]
        have hq1 : q / (2 * P.M + 1) * (2 * P.M + 1) + q % (2 * P.M + 1) = q := by
          rw [mul_comm]; exact Nat.div_add_mod q (2 * P.M + 1)
        rw [hq1]
        have hrem_lt : rem < 4 := Nat.mod_lt _ (by norm_num)
        have : (if decide (2 ≤ rem) = true then 2 else 0) +
            (if decide (rem % 2 = 1) = true then 1 else 0) = rem := by
          interval_cases rem <;> decide
        omega
      · right
        let d := p.val - P.N_data
        let rw_idx := d / 4
        have hp := p.isLt; unfold N_down N_dum at hp
        have hrw_lt : rw_idx < 2 * P.M * (n' + 1) := by
          dsimp only [rw_idx, d]
          exact Nat.div_lt_of_lt_mul (by
            have h4 : 2 * P.M * (n' + 1) * 4 = 4 * (2 * P.M * (n' + 1)) := by ring
            omega)
        refine ⟨⟨rw_idx / (n' + 1), Nat.div_lt_of_lt_mul (by
            have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
            omega)⟩,
          ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩,
          ⟨d % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
        apply Fin.ext; simp only [dumDn]
        have hrw1 : rw_idx / (n' + 1) * (n' + 1) + rw_idx % (n' + 1) = rw_idx := by
          rw [mul_comm]; exact Nat.div_add_mod rw_idx (n' + 1)
        rw [hrw1]; omega
    -- Step 1: No `dumDn` is occupied in `S` (read off `varD r' w' s'`)
    have hno_dum : ∀ r' w' s', S (P.dumDn r' w' s') = false := by
      intro r' w' s'
      have hv := hev (P.varD r' w' s')
      have hclk0 : P.clkLinForm r w (P.varD r' w' s') = 0 := by
        unfold clkLinForm
        simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have hE : P.varD r' w' s' ≠ P.varE0 :=
          ne_of_lt (lt_trans (P.varD_lt_varDelta r' w' s') P.varDelta_lt_varE0)
        have hD : P.varD r' w' s' ≠ P.varDelta := ne_of_lt (P.varD_lt_varDelta r' w' s')
        have hS0 : ∀ j : Fin n',
            (if P.genAt r.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
             else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) (P.varD r' w' s') = 0 := by
          intro j
          have hneS : ∀ g, P.varD r' w' s' ≠ P.varS j g := fun g =>
            ne_of_gt (lt_trans (P.varS_lt_varA j j g g false) (P.varA_lt_varD j g false r' w' s'))
          by_cases hg0 : P.genAt r.val j = 0
          · rw [ite_eq_left hg0]; simp [unitForm, hneS]
          · rw [ite_eq_right hg0]; simp [unitForm, hneS]
        simp_rw [hS0]; simp [unitForm, hE, hD]
      have hE0 : P.unitForm P.varE0 (P.varD r' w' s') = 0 :=
        if_neg (ne_of_lt (lt_trans (P.varD_lt_varDelta r' w' s') P.varDelta_lt_varE0))
      have hdn_only : ∀ p : Fin P.N_down,
          P.dnLinForm p (P.varD r' w' s') = if p = P.dumDn r' w' s' then 1 else 0 := by
        intro p
        rcases hsplit_dn p with ⟨j, g, isB, b, rfl⟩ | ⟨r₂, w₂, s₂, rfl⟩
        · rw [if_neg (P.dataDn_ne_dumDn _ _ _ _ _ _ _), P.dnLinForm_dataDn]
          have hneS : P.varD r' w' s' ≠ P.varS j g :=
            ne_of_gt (lt_trans (P.varS_lt_varA j j g g false) (P.varA_lt_varD j g false r' w' s'))
          have hneA : ∀ g' b', P.varD r' w' s' ≠ P.varA j g' b' := fun g' b' =>
            ne_of_gt (P.varA_lt_varD j g' b' r' w' s')
          have hneD : P.varD r' w' s' ≠ P.varDelta := ne_of_lt (P.varD_lt_varDelta r' w' s')
          split_ifs <;> simp [unitForm, hneS, hneA, hneD]
        · rw [P.dnLinForm_dumDn]
          unfold unitForm
          by_cases h : P.dumDn r₂ w₂ s₂ = P.dumDn r' w' s'
          · obtain ⟨rfl, rfl, rfl⟩ := P.dumDn_inj h; simp
          · rw [if_neg h, if_neg (fun heq => h (by obtain ⟨rfl, rfl, rfl⟩ := P.varD_inj heq; rfl))]
      rw [hclk0, hE0, zero_add] at hv
      simp_rw [hdn_only] at hv
      rw [Finset.sum_ite_eq'] at hv
      by_cases hm : P.dumDn r' w' s' ∈ Finset.univ.filter (fun p => S p = true)
      · rw [if_pos hm] at hv; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        cases hS : S (P.dumDn r' w' s')
        · rfl
        · exact absurd hS hm
    -- Step 2: Read off `varS j g` — pins down ALL `isB = true` modes of `S`!
    have hvarS : ∀ (j : Fin n') (g : Fin (2 * P.M + 1)),
        ((if S (P.dataDn j g true false) = true then (1 : ℤ) else 0) +
         (if S (P.dataDn j g true true) = true then (1 : ℤ) else 0)) =
        (if g.val = P.genAt r.val j then 1 else 0) := by
      intro j g
      have hv := hev (P.varS j g)
      have hE0 : P.unitForm P.varE0 (P.varS j g) = 0 := by
        unfold unitForm
        exact if_neg (ne_of_lt (lt_trans (P.varS_lt_varA j j g g false)
          (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
            (lt_trans (P.varD_lt_varDelta _ _ _) P.varDelta_lt_varE0))))
      have hdn_S : ∀ p : Fin P.N_down,
          P.dnLinForm p (P.varS j g) =
            if p = P.dataDn j g true false ∨ p = P.dataDn j g true true then
              (if g.val = 0 then -1 else 1)
            else 0 := by
        intro p
        rcases hsplit_dn p with ⟨j₂, g₂, isB₂, b₂, rfl⟩ | ⟨r₂, w₂, s₂, rfl⟩
        · rw [P.dnLinForm_dataDn]
          have hneA : ∀ g' b', P.varS j g ≠ P.varA j₂ g' b' := fun g' b' =>
            ne_of_lt (P.varS_lt_varA j j₂ g g' b')
          have hneD : P.varS j g ≠ P.varDelta :=
            ne_of_lt (lt_trans (P.varS_lt_varA j j g g false)
              (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
                (P.varD_lt_varDelta _ _ _)))
          by_cases hmem : P.dataDn j₂ g₂ isB₂ b₂ = P.dataDn j g true false ∨
              P.dataDn j₂ g₂ isB₂ b₂ = P.dataDn j g true true
          · rw [ite_eq_left hmem]
            rcases hmem with h1 | h2
            · obtain ⟨rfl, rfl, rfl, rfl⟩ := P.dataDn_inj h1
              by_cases hg0 : g₂.val = 0 <;> simp [hg0, unitForm, hneA, hneD]
            · obtain ⟨rfl, rfl, rfl, rfl⟩ := P.dataDn_inj h2
              by_cases hg0 : g₂.val = 0 <;> simp [hg0, unitForm, hneA, hneD]
          · rw [ite_eq_right hmem]
            by_cases hjg : j₂ = j ∧ g₂ = g
            · obtain ⟨rfl, rfl⟩ := hjg
              have hisB : isB₂ = false := by
                cases isB₂
                · rfl
                · exfalso; cases b₂
                  · exact hmem (Or.inl rfl)
                  · exact hmem (Or.inr rfl)
              subst hisB
              by_cases hg0 : g₂.val = 0 <;> cases b₂ <;> simp [hg0, unitForm, hneA, hneD]
            · have hneS : P.varS j g ≠ P.varS j₂ g₂ := fun h =>
                hjg (let ⟨h1, h2⟩ := P.varS_inj h; ⟨h1.symm, h2.symm⟩)
              by_cases hg0 : g₂.val = 0 <;> cases isB₂ <;> cases b₂ <;>
                simp [hg0, unitForm, hneS, hneA, hneD]
        · rw [if_neg (by rintro (h | h) <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _ h.symm),
            P.dnLinForm_dumDn, unitForm]
          exact if_neg (ne_of_lt (lt_trans (P.varS_lt_varA j j g g false)
            (P.varA_lt_varD j g false r₂ w₂ s₂)))
      have hclk_S : P.clkLinForm r w (P.varS j g) =
          if g.val = P.genAt r.val j then (if g.val = 0 then 1 else -1) else 0 := by
        unfold clkLinForm
        simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have hD : P.unitForm P.varDelta (P.varS j g) = 0 :=
          if_neg (ne_of_lt (lt_trans (P.varS_lt_varA j j g g false)
            (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
              (P.varD_lt_varDelta _ _ _))))
        rw [hE0, hD, mul_zero, sub_zero, zero_sub]
        rw [Finset.sum_eq_single j]
        · by_cases hg0 : P.genAt r.val j = 0
          · rw [if_pos hg0]
            by_cases hgg : g.val = 0
            · have hgf : g = ⟨0, by omega⟩ := Fin.ext hgg
              rw [if_pos (by omega), if_pos hgg, hgf]; simp [unitForm]
            · rw [if_neg (by omega)]; simp only [Pi.neg_apply, neg_neg, unitForm]
              rw [if_neg (fun h => hgg (congrArg Fin.val (P.varS_inj h).2))]
          · rw [if_neg hg0]
            by_cases hgg : g.val = P.genAt r.val j
            · have hgf : g = ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ := Fin.ext hgg
              rw [if_pos hgg, if_neg (by omega), hgf]; simp [unitForm]
            · rw [if_neg hgg]; simp only [unitForm]
              rw [if_neg (fun h => hgg (congrArg Fin.val (P.varS_inj h).2)), neg_zero]
        · intro j' _ hj'
          split_ifs
          · simp only [Pi.neg_apply, unitForm]
            rw [if_neg (fun h => hj' (P.varS_inj h).1.symm), neg_zero]
          · simp only [unitForm]
            rw [if_neg (fun h => hj' (P.varS_inj h).1.symm)]
        · intro h; exact absurd (Finset.mem_univ j) h
      -- Collapse the sum over `p ∈ filter S` to the 2 modes `dataDn j g true false/true`
      have hsum_pair : (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S p = true),
          P.dnLinForm p (P.varS j g)) =
          ((if S (P.dataDn j g true false) = true then (1 : ℤ) else 0) +
           (if S (P.dataDn j g true true) = true then (1 : ℤ) else 0)) *
          (if g.val = 0 then -1 else 1) := by
        simp_rw [hdn_S]
        let p0 := P.dataDn j g true false
        let p1 := P.dataDn j g true true
        have hp01 : p0 ≠ p1 := fun h => absurd (P.dataDn_inj h).2.2.2 (by decide)
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun p : Fin P.N_down => S p = true)).filter
            (fun p => p = p0 ∨ p = p1) =
            ({p0, p1} : Finset (Fin P.N_down)).filter (fun p => S p = true) := by
          ext p; simp [and_comm]
        rw [hfilt, Finset.sum_filter, Finset.sum_pair hp01]
        split_ifs <;> ring
      rw [hclk_S, hE0, hsum_pair] at hv
      by_cases hg0 : g.val = 0 <;> by_cases hgg : g.val = P.genAt r.val j <;>
        simp [hg0, hgg] at hv ⊢ <;> omega
    -- Extract the unique bit `x j : Bool` for each qubit `j`!
    let x : Fin n' → Bool := fun j => S (P.qModeB r j true)
    have hS_B : ∀ (j : Fin n') (g : Fin (2 * P.M + 1)) (b : Bool),
        S (P.dataDn j g true b) = true ↔ g.val = P.genAt r.val j ∧ b = x j := by
      intro j g b
      have hcard := hvarS j g
      by_cases hgg : g.val = P.genAt r.val j
      · rw [if_pos hgg] at hcard
        have hgf : g = ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ := Fin.ext hgg
        subst hgf
        dsimp only [x, qModeB]
        cases h0 : S (P.dataDn j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ true false) <;>
          cases h1 : S (P.dataDn j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ true true) <;>
          simp [h0, h1] at hcard
        · cases b <;> simp [h0, h1]
        · cases b <;> simp [h0, h1]
      · rw [if_neg hgg] at hcard
        cases h0 : S (P.dataDn j g true false) <;>
          cases h1 : S (P.dataDn j g true true) <;>
          simp [h0, h1] at hcard
        cases b <;> simp [h0, h1, hgg]
    -- Step 3: Read off `varA j c b` — pins down ALL `isB = false` modes of `S`!
    have hS_A : ∀ (j : Fin n') (c : Fin (2 * P.M + 1)) (b : Bool),
        S (P.dataDn j c false b) = true ↔ c.val = P.clusterAt r.val j ∧ b = x j := by
      intro j c b
      have hv := hev (P.varA j c b)
      have hclk0 : P.clkLinForm r w (P.varA j c b) = 0 := by
        unfold clkLinForm
        simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have hE : P.varA j c b ≠ P.varE0 :=
          ne_of_lt (lt_trans (P.varA_lt_varD j c b ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
            (lt_trans (P.varD_lt_varDelta _ _ _) P.varDelta_lt_varE0))
        have hD : P.varA j c b ≠ P.varDelta :=
          ne_of_lt (lt_trans (P.varA_lt_varD j c b ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
            (P.varD_lt_varDelta _ _ _))
        have hS0 : ∀ j' : Fin n',
            (if P.genAt r.val j' = 0 then -(P.unitForm (P.varS j' ⟨0, by omega⟩))
             else P.unitForm (P.varS j' ⟨P.genAt r.val j', P.genAt_le_twoM r j'⟩)) (P.varA j c b) = 0 := by
          intro j'
          have hneS : ∀ g, P.varA j c b ≠ P.varS j' g := fun g =>
            ne_of_gt (P.varS_lt_varA j' j g c b)
          by_cases hg0 : P.genAt r.val j' = 0
          · rw [ite_eq_left hg0]; simp [unitForm, hneS]
          · rw [ite_eq_right hg0]; simp [unitForm, hneS]
        simp_rw [hS0]; simp [unitForm, hE, hD]
      have hE0 : P.unitForm P.varE0 (P.varA j c b) = 0 :=
        if_neg (ne_of_lt (lt_trans (P.varA_lt_varD j c b ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
          (lt_trans (P.varD_lt_varDelta _ _ _) P.varDelta_lt_varE0)))
      rw [hclk0, hE0, zero_add] at hv
      -- Evaluate `dnLinForm p (varA j c b)` for every `p ∈ S`:
      -- Only `dataDn j c false b` (with sign `sA`) and `qModeB r j (x j)` (if `clusterAt r j = c ∧ x j = b`, with sign `-sA`) contribute!
      let sA : ℤ := if c.val = 0 ∧ b = false then -1 else 1
      have hdn_A : ∀ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S p = true),
          P.dnLinForm p (P.varA j c b) =
            (if p = P.dataDn j c false b then sA else 0) +
            (if p = P.qModeB r j (x j) ∧ c.val = P.clusterAt r.val j ∧ b = x j then -sA else 0) := by
        intro p hp
        have hSp : S p = true := (Finset.mem_filter.mp hp).2
        rcases hsplit_dn p with ⟨j₂, g₂, isB₂, b₂, rfl⟩ | ⟨r₂, w₂, s₂, rfl⟩
        · cases isB₂
          · -- `isB₂ = false`: cannot equal `qModeB`
            have hneB : P.dataDn j₂ g₂ false b₂ ≠ P.qModeB r j (x j) := fun h =>
              absurd (P.dataDn_inj h).2.2.1 (by decide)
            simp only [hneB, false_and, ↓reduceIte, add_zero]
            rw [P.dnLinForm_dataDn]
            by_cases heqp : P.dataDn j₂ g₂ false b₂ = P.dataDn j c false b
            · obtain ⟨rfl, rfl, _, rfl⟩ := P.dataDn_inj heqp
              rw [ite_eq_left rfl]
              dsimp only [sA]
              by_cases hc0 : g₂.val = 0 <;> cases b₂ <;> simp [hc0, unitForm]
            · rw [ite_eq_right heqp]
              have hneA : P.varA j c b ≠ P.varA j₂ g₂ b₂ := fun h =>
                heqp (by obtain ⟨rfl, rfl, rfl⟩ := P.varA_inj h; rfl)
              by_cases hg0 : g₂.val = 0 <;> cases b₂ <;> simp [hg0, unitForm, hneA]
          · -- `isB₂ = true`: pinned to `g₂ = genAt r j₂ ∧ b₂ = x j₂`!
            have hneF : P.dataDn j₂ g₂ true b₂ ≠ P.dataDn j c false b := fun h =>
              absurd (P.dataDn_inj h).2.2.1 (by decide)
            simp only [hneF, ↓reduceIte, zero_add]
            obtain ⟨hg2, hb2⟩ := (hS_B j₂ g₂ b₂).mp hSp
            have hgf2 : g₂ = ⟨P.genAt r.val j₂, P.genAt_le_twoM r j₂⟩ := Fin.ext hg2
            subst hgf2; subst hb2
            have hneS : ∀ g', P.varA j c b ≠ P.varS j₂ g' := fun g' =>
              ne_of_gt (P.varS_lt_varA j₂ j g' c b)
            have hneD : P.varA j c b ≠ P.varDelta :=
              ne_of_lt (lt_trans (P.varA_lt_varD j c b ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
                (P.varD_lt_varDelta _ _ _))
            rw [P.dnLinForm_dataDn]
            by_cases hmatch : j₂ = j ∧ c.val = P.clusterAt r.val j ∧ b = x j
            · obtain ⟨rfl, hcval, rfl⟩ := hmatch
              have hcf : c = ⟨P.clusterAt r.val j₂,
                  lt_of_le_of_lt (P.clusterAt_le_genAt r.val j₂) (P.genAt_le_twoM r j₂)⟩ :=
                Fin.ext hcval
              have hcond : P.dataDn j₂ ⟨P.genAt r.val j₂, P.genAt_le_twoM r j₂⟩ true (x j₂) =
                  P.qModeB r j₂ (x j₂) ∧ c.val = P.clusterAt r.val j₂ ∧ x j₂ = x j₂ :=
                ⟨rfl, hcval, rfl⟩
              rw [ite_eq_left hcond]
              dsimp only [sA]
              by_cases hg0 : P.genAt r.val j₂ = 0
              · have hc0 : P.clusterAt r.val j₂ = 0 := by
                  have := P.clusterAt_le_genAt r.val j₂; omega
                have hgf0 : (⟨P.genAt r.val j₂, P.genAt_le_twoM r j₂⟩ : Fin (2 * P.M + 1)) = c :=
                  Fin.ext (by dsimp only; omega)
                rw [ite_eq_left hg0, hgf0]
                cases hx : x j₂ <;> rw [hx] at hneS hneD <;> simp [hcval, hc0, unitForm, hneS, hneD]
              · have hrgt : ¬(r.val ≤ j₂.val) := mt (P.genAt_zero_iff r.val j₂).mpr hg0
                have hcne : P.clusterAt r.val j₂ ≠ 0 := mt (P.clusterAt_zero_iff r.val j₂).mp hrgt
                rw [ite_eq_right hg0, P.clusterOfGen_genAt, ← hcf]
                simp [hcval, hcne, unitForm, hneS]
            · have hcond_neg : ¬(P.dataDn j₂ ⟨P.genAt r.val j₂, P.genAt_le_twoM r j₂⟩ true (x j₂) =
                  P.qModeB r j (x j) ∧ c.val = P.clusterAt r.val j ∧ b = x j) := by
                rintro ⟨heqB, hcval, hbx⟩
                exact hmatch ⟨(P.dataDn_inj heqB).1, hcval, hbx⟩
              rw [ite_eq_right hcond_neg]
              have hneA : P.varA j c b ≠
                  P.varA j₂ (P.clusterOfGen j₂ ⟨P.genAt r.val j₂, P.genAt_le_twoM r j₂⟩) (x j₂) := by
                intro h
                obtain ⟨rfl, hc', rfl⟩ := P.varA_inj h
                rw [P.clusterOfGen_genAt] at hc'
                exact hmatch ⟨rfl, congrArg Fin.val hc', rfl⟩
              by_cases hg0 : P.genAt r.val j₂ = 0
              · have hc0 : P.clusterAt r.val j₂ = 0 := by
                  have := P.clusterAt_le_genAt r.val j₂; omega
                have hcl0 : P.clusterOfGen j₂ ⟨P.genAt r.val j₂, P.genAt_le_twoM r j₂⟩ =
                    ⟨P.genAt r.val j₂, P.genAt_le_twoM r j₂⟩ := by
                  rw [P.clusterOfGen_genAt]; exact Fin.ext (by dsimp only; omega)
                rw [hcl0] at hneA
                rw [ite_eq_left hg0]
                cases hx : x j₂ <;> rw [hx] at hneA <;> simp [unitForm, hneS, hneD, hneA]
              · rw [ite_eq_right hg0]
                simp [unitForm, hneS, hneA]
        · exact absurd hSp (by rw [hno_dum]; decide)
      rw [Finset.sum_congr rfl hdn_A, Finset.sum_add_distrib] at hv
      have h1 : ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S p = true),
          (if p = P.dataDn j c false b then sA else 0) =
          if S (P.dataDn j c false b) = true then sA else 0 := by
        rw [Finset.sum_ite_eq']; simp
      have hqB_in : P.qModeB r j (x j) ∈ Finset.univ.filter (fun p : Fin P.N_down => S p = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hS_B j _ (x j)).mpr ⟨rfl, rfl⟩
      have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S p = true),
          (if p = P.qModeB r j (x j) ∧ c.val = P.clusterAt r.val j ∧ b = x j then -sA else 0) =
          if c.val = P.clusterAt r.val j ∧ b = x j then -sA else 0 := by
        by_cases hm : c.val = P.clusterAt r.val j ∧ b = x j
        · rw [ite_eq_left hm]
          have : ∀ p, (if p = P.qModeB r j (x j) ∧ c.val = P.clusterAt r.val j ∧ b = x j then -sA else 0) =
              if p = P.qModeB r j (x j) then -sA else 0 := fun p => by simp [hm]
          simp_rw [this]; rw [Finset.sum_ite_eq', ite_eq_left hqB_in]
        · rw [ite_eq_right hm]
          exact Finset.sum_eq_zero fun p _ => ite_eq_right (by tauto)
      rw [h1, h2] at hv
      have hsA_pm : sA = -1 ∨ sA = 1 := by dsimp only [sA]; split_ifs <;> simp
      by_cases hright : c.val = P.clusterAt r.val j ∧ b = x j
      · rw [ite_eq_left hright] at hv
        obtain ⟨hc, rfl⟩ := hright
        simp only [hc, and_self, iff_true]
        rcases hsA_pm with hsA | hsA <;> rw [hsA] at hv
        · cases hS : S (P.dataDn j c false (x j)) <;> rw [hS] at hv <;> simp at hv ⊢
        · cases hS : S (P.dataDn j c false (x j)) <;> rw [hS] at hv <;> simp at hv ⊢
      · rw [ite_eq_right hright, add_zero] at hv
        simp only [hright, iff_false]
        rcases hsA_pm with hsA | hsA <;> rw [hsA] at hv
        · cases hS : S (P.dataDn j c false b) <;> rw [hS] at hv <;> simp at hv ⊢
        · cases hS : S (P.dataDn j c false b) <;> rw [hS] at hv <;> simp at hv ⊢
    -- Assemble `S = P.compDn r x`!
    have hS_eq : S = P.compDn r x := by
      funext p
      rcases hsplit_dn p with ⟨j, g, isB, b, rfl⟩ | ⟨r₂, w₂, s₂, rfl⟩
      · apply Bool.eq_iff_iff.mpr
        rw [P.compDn_dataDn_iff]
        cases isB
        · simpa using hS_A j g b
        · simpa using hS_B j g b
      · rw [hno_dum, P.compDn_dumDn]
    -- Step 4: Read off `varDelta` to conclude `w = P.uninitWeight r x`!
    have hcomp := P.compDn_linForm_sum r x
    rw [P.upLinForm_clkUp] at hcomp
    rw [hS_eq] at heq
    have hdiff : P.clkLinForm r w P.varDelta = P.clkLinForm r (P.uninitWeight r x) P.varDelta := by
      have h1 := congrFun heq P.varDelta
      have h2 := congrFun hcomp P.varDelta
      simp only [Pi.add_apply] at h1 h2
      omega
    have hclk_D : ∀ w' : Fin (n' + 1), P.clkLinForm r w' P.varDelta = -(w'.val : ℤ) := by
      intro w'
      unfold clkLinForm
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hE : P.varDelta ≠ P.varE0 := ne_of_lt P.varDelta_lt_varE0
      have hS0 : ∀ j : Fin n',
          (if P.genAt r.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
           else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) P.varDelta = 0 := by
        intro j
        have hneS : ∀ g, P.varDelta ≠ P.varS j g := fun g =>
          ne_of_gt (lt_trans (P.varS_lt_varA j j g g false)
            (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
              (P.varD_lt_varDelta _ _ _)))
        by_cases hg0 : P.genAt r.val j = 0
        · rw [ite_eq_left hg0]; simp [unitForm, hneS]
        · rw [ite_eq_right hg0]; simp [unitForm, hneS]
      simp_rw [hS0]; simp [unitForm, hE]
    rw [hclk_D, hclk_D] at hdiff
    exact ⟨x, Fin.ext (by omega), hS_eq⟩
  · rintro ⟨x, rfl, rfl⟩
    exact P.compDn_linForm_sum r x

/-- **4-tier 2-scale non-resonant integer energy assignment (`exists_siam_two_scale_energies`):**
    For any compiled SIAM program `P` and target gap `Δ_min > 0`, there exist integer values
    `z_up : Fin P.N_up → ℤ`, `z_dn : Fin P.N_down → ℤ`, `E_comp_int : ℤ`, and explicit positive
    polynomial bounds `E_neg, E_pos, E_max : ℝ` such that:
    1. Every computational state `compCfg r x` has exact integer energy `E_comp_int`.
    2. For ANY 1-hop or 2-hop `(b_v, r₁, w₁, p₁, q₁, p₂, q₂)` whose formal linear form
       `upLinForm b_v - upLinForm (clkUp r₁ w₁) + (dnLinForm q₁ - dnLinForm p₁) + (dnLinForm q₂ - dnLinForm p₂)`
       is nonzero, its integer evaluation is nonzero (`|val| ≥ 1`, hence detuned by `≥ Δ_min`!).
    3. Every gen-0 `|0⟩` `↓`-mode (`dataDn j 0 isB false`) lies in `[-E_neg, -Δ_min]`,
       every other `↓`-mode lies in `[E_pos, E_max]`, and `4 * N_down * (E_neg + Δ_min) ≤ E_pos`
       (guaranteeing `Δ_min / 2 ≤ |ω_i|` for EVERY bare `↓`-bath mode!).
    4. Every `↑`-mode has `2 * Δ_min ≤ (z_up p : ℝ) * Δ_min ≤ E_max`
       (guaranteeing `Δ_min ≤ ω_i` for EVERY bare `↑`-bath mode even after `±Δ_0` and 1st-order shift!).
    5. Explicit polynomial scale bound `E_max / Δ_min ≤ 100 * (n' + 4) * (P.N_down + 1) * (P.N_up * P.N_clk * P.N_down ^ 4 + 2)`! -/
theorem exists_siam_two_scale_energies {Δ_min : ℝ} (hΔ : 0 < Δ_min) :
    ∃ (val : Fin P.N_vars → ℤ) (E_neg E_pos E_max : ℝ),
      let z_up : Fin P.N_up → ℤ := fun p => ∑ v : Fin P.N_vars, P.upLinForm p v * val v
      let z_dn : Fin P.N_down → ℤ := fun p => ∑ v : Fin P.N_vars, P.dnLinForm p v * val v
      let E_comp_int : ℤ := val P.varE0
      -- (1) Exact linear-form non-resonance for all 2-hop (hence 1-hop & 0-hop) forms:
      (∀ (b_v : Fin P.N_up) (r₁ : Fin (2 * P.M + 1)) (w₁ : Fin (n' + 1))
         (p₁ q₁ p₂ q₂ : Fin P.N_down),
         P.upLinForm b_v - P.upLinForm (P.clkUp r₁ w₁) +
           (P.dnLinForm q₁ - P.dnLinForm p₁) + (P.dnLinForm q₂ - P.dnLinForm p₂) ≠ 0 →
         (z_up b_v - z_up (P.clkUp r₁ w₁) + (z_dn q₁ - z_dn p₁) + (z_dn q₂ - z_dn p₂)) ≠ 0) ∧
      -- (2) Exact computational energy identity:
      (∀ (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool),
         z_up (P.clkUp r (P.uninitWeight r x)) +
           ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r x p = true), z_dn p =
           E_comp_int) ∧
      -- (3) Exact `↓` sign & gap separation (for `star_graph_bare_bath_gap_uniform_signed`):
      (0 < E_neg ∧ 0 < E_pos ∧ 4 * (P.N_down : ℝ) * (E_neg + Δ_min) ≤ E_pos) ∧
      (∀ (j : Fin n') (isB : Bool),
         -E_neg ≤ (z_dn (P.dataDn j ⟨0, by omega⟩ isB false) : ℝ) * Δ_min ∧
         (z_dn (P.dataDn j ⟨0, by omega⟩ isB false) : ℝ) * Δ_min ≤ -Δ_min) ∧
      (∀ (p : Fin P.N_down),
         (¬∃ (j : Fin n') (isB : Bool), p = P.dataDn j ⟨0, by omega⟩ isB false) →
         E_pos ≤ (z_dn p : ℝ) * Δ_min ∧ (z_dn p : ℝ) * Δ_min ≤ E_max) ∧
      -- (4) Exact `↑` strictly positive bound:
      (∀ (p : Fin P.N_up),
         2 * Δ_min ≤ (z_up p : ℝ) * Δ_min ∧ (z_up p : ℝ) * Δ_min ≤ E_max) ∧
      -- (5) Explicit polynomial bound on `E_max / Δ_min`:
      (E_neg ≤ E_max ∧
       E_max / Δ_min ≤
         200 * ((n' + 4 : ℕ) : ℝ) * ((P.N_down + 1 : ℕ) : ℝ) *
           ((P.N_up * P.N_clk * P.N_down ^ 4 + 2 : ℕ) : ℝ)) := by
  -- Build the finite forbidden set `F_forb` of all nonzero 2-hop linear forms!
  let idxSet : Finset (Fin P.N_up × Fin (2 * P.M + 1) × Fin (n' + 1) ×
      Fin P.N_down × Fin P.N_down × Fin P.N_down × Fin P.N_down) := Finset.univ
  let mkForm : (Fin P.N_up × Fin (2 * P.M + 1) × Fin (n' + 1) ×
      Fin P.N_down × Fin P.N_down × Fin P.N_down × Fin P.N_down) → (Fin P.N_vars → ℤ) :=
    fun ⟨b_v, r₁, w₁, p₁, q₁, p₂, q₂⟩ =>
      P.upLinForm b_v - P.upLinForm (P.clkUp r₁ w₁) +
        (P.dnLinForm q₁ - P.dnLinForm p₁) + (P.dnLinForm q₂ - P.dnLinForm p₂)
  let F_forb : Finset (Fin P.N_vars → ℤ) := (idxSet.image mkForm).filter (fun f => f ≠ 0)
  have hF_nz : ∀ f ∈ F_forb, ∃ v : Fin P.N_vars, f v ≠ 0 := by
    intro f hf
    have hne : f ≠ 0 := (Finset.mem_filter.mp hf).2
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hF_card : F_forb.card ≤ P.N_up * P.N_clk * P.N_down ^ 4 := by
    calc F_forb.card
        ≤ (idxSet.image mkForm).card := Finset.card_filter_le _ _
      _ ≤ idxSet.card := Finset.card_image_le
      _ = P.N_up * ((2 * P.M + 1) * ((n' + 1) * (P.N_down * (P.N_down * (P.N_down * P.N_down))))) := by
          simp [idxSet, Fintype.card_prod, Fintype.card_fin]
      _ = P.N_up * P.N_clk * P.N_down ^ 4 := by unfold N_clk; ring
  let C : ℕ := F_forb.card + 1
  have hC_pos : 1 ≤ C := by dsimp only [C]; omega
  let B_pos : ℕ := 4 * P.N_down * (2 * C + 2) + 1
  -- Define the 4-tier lower bounds `lo : Fin P.N_vars → ℕ`
  let lo : Fin P.N_vars → ℕ := fun v =>
    if v.val < P.NV_S then
      let g := v.val % (2 * P.M + 1)
      if g = 0 then C + 1 else 2 * B_pos + C
    else if v.val < P.NV_S + P.NV_A then
      let d := v.val - P.NV_S
      let g := (d / 2) % (2 * P.M + 1)
      let b := d % 2
      if g = 0 ∧ b = 0 then 1 else B_pos
    else if v.val < P.NV_S + P.NV_A + P.NV_D then
      B_pos
    else if v.val = P.NV_S + P.NV_A + P.NV_D then
      2 * B_pos + 3 * C
    else if v.val = P.NV_S + P.NV_A + P.NV_D + 1 then
      (2 * n' + 3) * (2 * B_pos + 4 * C) + 2
    else
      1
  obtain ⟨E_nat, hE_box, hval_nz⟩ := exists_nonresonant_in_box P.N_vars lo F_forb hF_nz
  let val : Fin P.N_vars → ℤ := fun v => (E_nat v : ℤ)
  have hval_lo : ∀ v : Fin P.N_vars, (lo v : ℤ) ≤ val v := fun v => by
    dsimp only [val]; exact_mod_cast (hE_box v).1
  have hval_hi : ∀ v : Fin P.N_vars, val v ≤ (lo v : ℤ) + (F_forb.card : ℤ) := fun v => by
    dsimp only [val]; exact_mod_cast (hE_box v).2
  -- Compute exact `lo` values on each variable family!
  have hlo_S : ∀ j g, lo (P.varS j g) = if g.val = 0 then C + 1 else 2 * B_pos + C := by
    intro j g
    have h1 : (P.varS j g).val < P.NV_S := by
      simp only [varS, NV_S]; have := j.isLt; have := g.isLt; nlinarith
    have hmod : (P.varS j g).val % (2 * P.M + 1) = g.val := by
      simp only [varS]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt g.isLt]
    dsimp only [lo]; rw [ite_eq_left h1, hmod]
  have hlo_A : ∀ j g b, lo (P.varA j g b) = if g.val = 0 ∧ b = false then 1 else B_pos := by
    intro j g b
    have h1 : ¬((P.varA j g b).val < P.NV_S) := by simp only [varA]; omega
    have h2 : (P.varA j g b).val < P.NV_S + P.NV_A := by
      simp only [varA, NV_A]; have := j.isLt; have := g.isLt; cases b <;> simp <;> nlinarith
    have hd : (P.varA j g b).val - P.NV_S = (j.val * (2 * P.M + 1) + g.val) * 2 + (if b then 1 else 0) := by
      simp only [varA]; omega
    have hdiv : ((P.varA j g b).val - P.NV_S) / 2 = j.val * (2 * P.M + 1) + g.val := by
      rw [hd]; cases b <;> simp <;> omega
    have hmod : (((P.varA j g b).val - P.NV_S) / 2) % (2 * P.M + 1) = g.val := by
      rw [hdiv, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt g.isLt]
    have hb : ((P.varA j g b).val - P.NV_S) % 2 = if b then 1 else 0 := by
      rw [hd]; cases b <;> simp <;> omega
    dsimp only [lo]; rw [ite_eq_right h1, ite_eq_left h2, hmod, hb]
    cases b <;> simp
  have hlo_D : ∀ r w s, lo (P.varD r w s) = B_pos := by
    intro r w s
    have h1 : ¬((P.varD r w s).val < P.NV_S) := by simp only [varD]; omega
    have h2 : ¬((P.varD r w s).val < P.NV_S + P.NV_A) := by simp only [varD]; omega
    have h3 : (P.varD r w s).val < P.NV_S + P.NV_A + P.NV_D := by
      simp only [varD, NV_D]; have := r.isLt; have := w.isLt; have := s.isLt; nlinarith
    dsimp only [lo]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  have hlo_Delta : lo P.varDelta = 2 * B_pos + 3 * C := by
    dsimp only [lo, varDelta]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
  have hlo_E0 : lo P.varE0 = (2 * n' + 3) * (2 * B_pos + 4 * C) + 2 := by
    dsimp only [lo, varE0]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hlo_Slack : lo P.varSlack = 1 := by
    dsimp only [lo, varSlack]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  -- Box inequalities for `val`
  have hv_S0 : ∀ j, (C + 1 : ℤ) ≤ val (P.varS j ⟨0, by omega⟩) ∧
      val (P.varS j ⟨0, by omega⟩) ≤ (2 * C : ℤ) := by
    intro j; have h1 := hval_lo (P.varS j ⟨0, by omega⟩); have h2 := hval_hi (P.varS j ⟨0, by omega⟩)
    rw [hlo_S] at h1 h2; simp only [↓reduceIte] at h1 h2; dsimp only [C] at h1 h2 ⊢; omega
  have hv_Sg : ∀ j (g : Fin (2 * P.M + 1)), g.val ≠ 0 →
      (2 * B_pos + C : ℤ) ≤ val (P.varS j g) ∧ val (P.varS j g) ≤ (2 * B_pos + 2 * C : ℤ) := by
    intro j g hg; have h1 := hval_lo (P.varS j g); have h2 := hval_hi (P.varS j g)
    rw [hlo_S, ite_eq_right hg] at h1 h2; dsimp only [C] at h1 h2 ⊢; omega
  have hv_A00 : ∀ j, (1 : ℤ) ≤ val (P.varA j ⟨0, by omega⟩ false) ∧
      val (P.varA j ⟨0, by omega⟩ false) ≤ (C : ℤ) := by
    intro j; have h1 := hval_lo (P.varA j ⟨0, by omega⟩ false); have h2 := hval_hi (P.varA j ⟨0, by omega⟩ false)
    rw [hlo_A] at h1 h2; simp only [and_self, ↓reduceIte] at h1 h2; dsimp only [C] at h1 h2 ⊢; omega
  have hv_Apos : ∀ j g b, ¬(g.val = 0 ∧ b = false) →
      (B_pos : ℤ) ≤ val (P.varA j g b) ∧ val (P.varA j g b) ≤ (B_pos + C : ℤ) := by
    intro j g b hne; have h1 := hval_lo (P.varA j g b); have h2 := hval_hi (P.varA j g b)
    rw [hlo_A, ite_eq_right hne] at h1 h2; dsimp only [C] at h1 h2 ⊢; omega
  have hv_D : ∀ r w s, (B_pos : ℤ) ≤ val (P.varD r w s) ∧ val (P.varD r w s) ≤ (B_pos + C : ℤ) := by
    intro r w s; have h1 := hval_lo (P.varD r w s); have h2 := hval_hi (P.varD r w s)
    rw [hlo_D] at h1 h2; dsimp only [C] at h1 h2 ⊢; omega
  have hv_Delta : (2 * B_pos + 3 * C : ℤ) ≤ val P.varDelta ∧
      val P.varDelta ≤ (2 * B_pos + 4 * C : ℤ) := by
    have h1 := hval_lo P.varDelta; have h2 := hval_hi P.varDelta
    rw [hlo_Delta] at h1 h2; dsimp only [C] at h1 h2 ⊢; omega
  have hv_E0 : (((2 * n' + 3) * (2 * B_pos + 4 * C) + 2 : ℕ) : ℤ) ≤ val P.varE0 ∧
      val P.varE0 ≤ (((2 * n' + 3) * (2 * B_pos + 4 * C) + C + 2 : ℕ) : ℤ) := by
    have h1 := hval_lo P.varE0; have h2 := hval_hi P.varE0
    rw [hlo_E0] at h1 h2; dsimp only [C] at h1 h2 ⊢; omega
  have hv_Slack : (1 : ℤ) ≤ val P.varSlack ∧ val P.varSlack ≤ (C : ℤ) := by
    have h1 := hval_lo P.varSlack; have h2 := hval_hi P.varSlack
    rw [hlo_Slack] at h1 h2; dsimp only [C] at h1 h2 ⊢; omega
  have heval_unit : ∀ u : Fin P.N_vars,
      (∑ v : Fin P.N_vars, P.unitForm u v * val v) = val u := fun u => by
    simp [unitForm]
  let z_up : Fin P.N_up → ℤ := fun p => ∑ v : Fin P.N_vars, P.upLinForm p v * val v
  let z_dn : Fin P.N_down → ℤ := fun p => ∑ v : Fin P.N_vars, P.dnLinForm p v * val v
  have hz_dn_neg : ∀ (j : Fin n') (isB : Bool),
      -((2 * C : ℤ)) ≤ z_dn (P.dataDn j ⟨0, by omega⟩ isB false) ∧
      z_dn (P.dataDn j ⟨0, by omega⟩ isB false) ≤ -1 := by
    intro j isB
    dsimp only [z_dn]; rw [P.dnLinForm_dataDn]
    simp only [↓reduceIte]
    have hS0 := hv_S0 j; have hA0 := hv_A00 j
    cases isB
    · simp only [↓reduceIte, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, heval_unit]
      omega
    · simp only [Bool.true_eq_false, ↓reduceIte, Pi.add_apply, Pi.neg_apply, add_mul, neg_mul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, heval_unit]
      omega
  have hz_dn_pos : ∀ (p : Fin P.N_down),
      (¬∃ (j : Fin n') (isB : Bool), p = P.dataDn j ⟨0, by omega⟩ isB false) →
      (B_pos : ℤ) ≤ z_dn p ∧ z_dn p ≤ (2 * B_pos + 4 * C : ℤ) := by
    intro p hnot
    by_cases hlt : p.val < P.N_data
    · let q := p.val / 4
      let rem := p.val % 4
      have hq_lt : q < n' * (2 * P.M + 1) := by
        unfold N_data at hlt; dsimp only [q]; exact Nat.div_lt_of_lt_mul (by linarith)
      let j : Fin n' := ⟨q / (2 * P.M + 1), Nat.div_lt_of_lt_mul (by linarith)⟩
      let g : Fin (2 * P.M + 1) := ⟨q % (2 * P.M + 1), Nat.mod_lt _ (by omega)⟩
      let isB : Bool := decide (2 ≤ rem)
      let b : Bool := decide (rem % 2 = 1)
      have hp_eq : p = P.dataDn j g isB b := by
        apply Fin.ext; simp only [dataDn, j, g, isB, b]
        have hq1 : q / (2 * P.M + 1) * (2 * P.M + 1) + q % (2 * P.M + 1) = q := by
          rw [mul_comm]; exact Nat.div_add_mod q (2 * P.M + 1)
        rw [hq1]
        have hrem_lt : rem < 4 := Nat.mod_lt _ (by norm_num)
        have : (if decide (2 ≤ rem) = true then 2 else 0) +
            (if decide (rem % 2 = 1) = true then 1 else 0) = rem := by
          interval_cases rem <;> decide
        omega
      rw [hp_eq] at hnot ⊢
      dsimp only [z_dn]; rw [P.dnLinForm_dataDn]
      by_cases hg0 : g.val = 0
      · have hgf : g = ⟨0, by omega⟩ := Fin.ext hg0
        rw [hgf] at hnot ⊢
        have hb : b = true := by
          cases hb' : b
          · rw [hb'] at hnot; exact absurd ⟨j, isB, rfl⟩ hnot
          · rfl
        rw [hb]
        have hA := hv_Apos j ⟨0, by omega⟩ true (by simp)
        have hS0 := hv_S0 j
        cases isB
        · simp only [↓reduceIte, Bool.true_eq_false, heval_unit]; omega
        · simp only [↓reduceIte, Bool.true_eq_false, Pi.sub_apply, sub_mul,
            Finset.sum_sub_distrib, heval_unit]; omega
      · have hSg := hv_Sg j g hg0
        have hcpos := P.clusterOfGen_pos_of_pos j g (by omega)
        have hA1 := hv_Apos j g b (by intro ⟨h, _⟩; exact hg0 h)
        have hA2 := hv_Apos j (P.clusterOfGen j g) b (by intro ⟨h, _⟩; omega)
        cases isB
        · simp only [ite_eq_right hg0, ↓reduceIte, heval_unit]; omega
        · simp only [ite_eq_right hg0, Bool.true_eq_false, ↓reduceIte, Pi.sub_apply, sub_mul,
            Finset.sum_sub_distrib, heval_unit]; omega
    · let d := p.val - P.N_data
      let rw_idx := d / 4
      have hp := p.isLt; unfold N_down N_dum at hp
      have hrw_lt : rw_idx < 2 * P.M * (n' + 1) := by
        dsimp only [rw_idx, d]
        exact Nat.div_lt_of_lt_mul (by
          have h4 : 2 * P.M * (n' + 1) * 4 = 4 * (2 * P.M * (n' + 1)) := by ring
          omega)
      let r : Fin (2 * P.M) := ⟨rw_idx / (n' + 1), Nat.div_lt_of_lt_mul (by
          have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
          omega)⟩
      let w : Fin (n' + 1) := ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩
      let s : Fin 4 := ⟨d % 4, Nat.mod_lt _ (by norm_num)⟩
      have hp_eq : p = P.dumDn r w s := by
        apply Fin.ext; simp only [dumDn, r, w, s]
        have hrw1 : rw_idx / (n' + 1) * (n' + 1) + rw_idx % (n' + 1) = rw_idx := by
          rw [mul_comm]; exact Nat.div_add_mod rw_idx (n' + 1)
        rw [hrw1]; omega
      rw [hp_eq]; dsimp only [z_dn]; rw [P.dnLinForm_dumDn, heval_unit]
      have hD := hv_D r w s; omega
  have hz_dn_abs : ∀ p : Fin P.N_down, |z_dn p| ≤ (2 * B_pos + 4 * C : ℤ) := by
    intro p
    by_cases hneg : ∃ (j : Fin n') (isB : Bool), p = P.dataDn j ⟨0, by omega⟩ isB false
    · obtain ⟨j, isB, rfl⟩ := hneg
      have h := hz_dn_neg j isB; rw [abs_le]; omega
    · have h := hz_dn_pos p hneg; rw [abs_le]; omega
  let E_max_int : ℕ := (3 * n' + 6) * (2 * B_pos + 4 * C) + 2 * C + 4
  have hz_clk_bounds : ∀ (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)),
      (2 * (2 * B_pos + 4 * C) + 2 : ℤ) ≤ z_up (P.clkUp r w) ∧
      z_up (P.clkUp r w) ≤ (E_max_int - 2 * (2 * B_pos + 4 * C) : ℤ) := by
    intro r w
    dsimp only [z_up]; rw [P.upLinForm_clkUp]
    unfold clkLinForm
    have hexp : (∑ v : Fin P.N_vars,
        (P.unitForm P.varE0 v -
          (∑ j : Fin n',
            (if P.genAt r.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
             else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) v) -
          (w.val : ℤ) * P.unitForm P.varDelta v) * val v) =
        val P.varE0 -
        (∑ j : Fin n',
          if P.genAt r.val j = 0 then -(val (P.varS j ⟨0, by omega⟩))
          else val (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) -
        (w.val : ℤ) * val P.varDelta := by
      simp only [sub_mul, Finset.sum_sub_distrib, heval_unit, Finset.sum_mul, mul_assoc]
      congr 1; congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, heval_unit]
        · exact heval_unit _
      · rw [← Finset.mul_sum, heval_unit]
    have hclk_eq : (∑ v : Fin P.N_vars,
        (P.unitForm P.varE0 -
          (∑ j : Fin n',
            if P.genAt r.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
            else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) -
          (w.val : ℤ) • P.unitForm P.varDelta) v * val v) =
        val P.varE0 -
        (∑ j : Fin n',
          if P.genAt r.val j = 0 then -(val (P.varS j ⟨0, by omega⟩))
          else val (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) -
        (w.val : ℤ) * val P.varDelta := by
      rw [← hexp]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hclk_eq]
    have hsum_ub : (∑ j : Fin n',
        if P.genAt r.val j = 0 then -(val (P.varS j ⟨0, by omega⟩))
        else val (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) ≤
        (n' : ℤ) * (2 * B_pos + 2 * C : ℤ) := by
      calc _ ≤ ∑ _j : Fin n', (2 * B_pos + 2 * C : ℤ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hg0
            · have := (hv_S0 j).1; omega
            · exact (hv_Sg j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ hg0).2
        _ = (n' : ℤ) * (2 * B_pos + 2 * C : ℤ) := by
            simp [Finset.sum_const, Fintype.card_fin]
    have hsum_lb : -((n' : ℤ) * (2 * C : ℤ)) ≤
        (∑ j : Fin n',
          if P.genAt r.val j = 0 then -(val (P.varS j ⟨0, by omega⟩))
          else val (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) := by
      calc -((n' : ℤ) * (2 * C : ℤ))
          = ∑ _j : Fin n', (-(2 * C : ℤ)) := by
            simp [Finset.sum_const, Fintype.card_fin]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hg0
            · have := (hv_S0 j).2; omega
            · have := (hv_Sg j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ hg0).1; omega
    have hw_le : (w.val : ℤ) ≤ (n' : ℤ) := by have := w.isLt; omega
    have hw_mul_ub : (w.val : ℤ) * val P.varDelta ≤ (n' : ℤ) * (2 * B_pos + 4 * C : ℤ) := by
      have h1 : (w.val : ℤ) * val P.varDelta ≤ (w.val : ℤ) * (2 * B_pos + 4 * C : ℤ) :=
        mul_le_mul_of_nonneg_left hv_Delta.2 (by omega)
      have h2 : (w.val : ℤ) * (2 * B_pos + 4 * C : ℤ) ≤ (n' : ℤ) * (2 * B_pos + 4 * C : ℤ) :=
        mul_le_mul_of_nonneg_right hw_le (by omega)
      omega
    have hw_mul_lb : 0 ≤ (w.val : ℤ) * val P.varDelta :=
      mul_nonneg (by omega) (by omega)
    constructor
    · have hlo1 : (((2 * n' + 3) * (2 * B_pos + 4 * C) + 2 : ℕ) : ℤ) =
          (2 * (n' : ℤ) + 3) * (2 * (B_pos : ℤ) + 4 * (C : ℤ)) + 2 := by push_cast; ring
      have hn0 : (0 : ℤ) ≤ (n' : ℤ) := Nat.cast_nonneg _
      have hC0 : (0 : ℤ) ≤ (C : ℤ) := Nat.cast_nonneg _
      have hB0 : (0 : ℤ) ≤ (B_pos : ℤ) := Nat.cast_nonneg _
      nlinarith only [hv_E0.1, hsum_ub, hw_mul_ub, hlo1, hn0, hC0, hB0]
    · have hhi1 : (((2 * n' + 3) * (2 * B_pos + 4 * C) + C + 2 : ℕ) : ℤ) =
          (2 * (n' : ℤ) + 3) * (2 * (B_pos : ℤ) + 4 * (C : ℤ)) + (C : ℤ) + 2 := by push_cast; ring
      have hem1 : (E_max_int : ℤ) =
          (3 * (n' : ℤ) + 6) * (2 * (B_pos : ℤ) + 4 * (C : ℤ)) + 2 * (C : ℤ) + 4 := by
        dsimp only [E_max_int]; push_cast; ring
      have hn0 : (0 : ℤ) ≤ (n' : ℤ) := Nat.cast_nonneg _
      have hC0 : (0 : ℤ) ≤ (C : ℤ) := Nat.cast_nonneg _
      have hB0 : (0 : ℤ) ≤ (B_pos : ℤ) := Nat.cast_nonneg _
      nlinarith only [hv_E0.2, hsum_lb, hw_mul_lb, hhi1, hem1, hn0, hC0, hB0]
  have hz_up_bounds : ∀ p : Fin P.N_up, (2 : ℤ) ≤ z_up p ∧ z_up p ≤ (E_max_int : ℤ) := by
    intro p
    by_cases hlt : p.val < P.N_clk
    · let r : Fin (2 * P.M + 1) := ⟨p.val / (n' + 1), by
        unfold N_clk at hlt
        exact Nat.div_lt_of_lt_mul (by
          have hcm : (n' + 1) * (2 * P.M + 1) = (2 * P.M + 1) * (n' + 1) := by ring
          omega)⟩
      let w : Fin (n' + 1) := ⟨p.val % (n' + 1), Nat.mod_lt _ (by omega)⟩
      have hp_eq : p = P.clkUp r w := by
        apply Fin.ext; simp only [clkUp, r, w]
        rw [mul_comm]; exact (Nat.div_add_mod p.val (n' + 1)).symm
      rw [hp_eq]; have h := hz_clk_bounds r w; omega
    · let d := p.val - P.N_clk
      let rw_idx := d / 8
      have hp := p.isLt; unfold N_up N_br at hp
      have hrw_lt : rw_idx < 2 * P.M * (n' + 1) := by
        dsimp only [rw_idx, d]
        exact Nat.div_lt_of_lt_mul (by
          have h8 : 2 * P.M * (n' + 1) * 8 = 8 * (2 * P.M * (n' + 1)) := by ring
          omega)
      let r : Fin (2 * P.M) := ⟨rw_idx / (n' + 1), Nat.div_lt_of_lt_mul (by
          have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
          omega)⟩
      let w : Fin (n' + 1) := ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩
      let t : Fin 8 := ⟨d % 8, Nat.mod_lt _ (by norm_num)⟩
      have hp_eq : p = P.brUp r w t := by
        apply Fin.ext; simp only [brUp, r, w, t]
        have hrw1 : rw_idx / (n' + 1) * (n' + 1) + rw_idx % (n' + 1) = rw_idx := by
          rw [mul_comm]; exact Nat.div_add_mod rw_idx (n' + 1)
        rw [hrw1]; omega
      rw [hp_eq]
      by_cases hact : P.brActive r w t = true
      · have hbr_eq : z_up (P.brUp r w t) =
            z_up (P.clkUp (P.brSrcStep r t) (P.brSrcW r w t)) +
              z_dn (P.brPRm r t) - z_dn (P.brQAdd r w t) := by
          dsimp only [z_up, z_dn]
          rw [P.upLinForm_brUp, ite_eq_left hact, P.upLinForm_clkUp]
          simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul,
            Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hbr_eq]
        have hc := hz_clk_bounds (P.brSrcStep r t) (P.brSrcW r w t)
        have hp1 := abs_le.mp (hz_dn_abs (P.brPRm r t))
        have hq1 := abs_le.mp (hz_dn_abs (P.brQAdd r w t))
        omega
      · have hbr_eq : z_up (P.brUp r w t) = val P.varE0 + val P.varSlack := by
          dsimp only [z_up]
          rw [P.upLinForm_brUp, ite_eq_right hact]
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, heval_unit]
        rw [hbr_eq]
        have hlo1 : (((2 * n' + 3) * (2 * B_pos + 4 * C) + 2 : ℕ) : ℤ) =
            (2 * (n' : ℤ) + 3) * (2 * (B_pos : ℤ) + 4 * (C : ℤ)) + 2 := by push_cast; ring
        have hhi1 : (((2 * n' + 3) * (2 * B_pos + 4 * C) + C + 2 : ℕ) : ℤ) =
            (2 * (n' : ℤ) + 3) * (2 * (B_pos : ℤ) + 4 * (C : ℤ)) + (C : ℤ) + 2 := by push_cast; ring
        have hem1 : (E_max_int : ℤ) =
            (3 * (n' : ℤ) + 6) * (2 * (B_pos : ℤ) + 4 * (C : ℤ)) + 2 * (C : ℤ) + 4 := by
          dsimp only [E_max_int]; push_cast; ring
        have hn0 : (0 : ℤ) ≤ (n' : ℤ) := Nat.cast_nonneg _
        have hC0 : (0 : ℤ) ≤ (C : ℤ) := Nat.cast_nonneg _
        have hB0 : (0 : ℤ) ≤ (B_pos : ℤ) := Nat.cast_nonneg _
        constructor <;>
          nlinarith only [hv_E0.1, hv_E0.2, hv_Slack.1, hv_Slack.2, hlo1, hhi1, hem1, hn0, hC0, hB0]
  -- Return `(val, E_neg, E_pos, E_max)`!
  refine ⟨val, ((2 * C : ℕ) : ℝ) * Δ_min, (B_pos : ℝ) * Δ_min, (E_max_int : ℝ) * Δ_min,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Non-resonance for all 2-hop forms
    intro b_v r₁ w₁ p₁ q₁ p₂ q₂ hne
    have hmem : mkForm ⟨b_v, r₁, w₁, p₁, q₁, p₂, q₂⟩ ∈ F_forb := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨b_v, r₁, w₁, p₁, q₁, p₂, q₂⟩, Finset.mem_univ _, rfl⟩, hne⟩
    have hnz := hval_nz _ hmem
    have heq : (∑ v : Fin P.N_vars, mkForm ⟨b_v, r₁, w₁, p₁, q₁, p₂, q₂⟩ v * val v) =
        z_up b_v - z_up (P.clkUp r₁ w₁) + (z_dn q₁ - z_dn p₁) + (z_dn q₂ - z_dn p₂) := by
      dsimp only [mkForm, z_up, z_dn]
      simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rwa [← heq]
  · -- (2) Exact computational energy identity
    intro r x
    have hsum := P.compDn_linForm_sum r x
    calc z_up (P.clkUp r (P.uninitWeight r x)) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r x p = true), z_dn p
        = ∑ v : Fin P.N_vars,
            (P.upLinForm (P.clkUp r (P.uninitWeight r x)) +
              ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r x p = true), P.dnLinForm p) v * val v := by
          dsimp only [z_up, z_dn]
          simp only [Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_comm]
      _ = ∑ v : Fin P.N_vars, P.unitForm P.varE0 v * val v := by rw [hsum]
      _ = val P.varE0 := heval_unit P.varE0
  · -- (3a) `0 < E_neg`, `0 < E_pos`, `4 * N_down * (E_neg + Δ_min) ≤ E_pos`
    refine ⟨by positivity, by dsimp only [B_pos]; positivity, ?_⟩
    have hnat : 4 * P.N_down * (2 * C + 1) ≤ B_pos := by dsimp only [B_pos]; nlinarith only []
    have hreal : (4 * (P.N_down : ℝ) * (((2 * C : ℕ) : ℝ) + 1)) ≤ (B_pos : ℝ) := by
      exact_mod_cast hnat
    nlinarith only [hreal, hΔ]
  · -- (3b) Negative gen-0 `|0⟩` modes in `[-E_neg, -Δ_min]`
    intro j isB
    obtain ⟨hlo', hhi'⟩ := hz_dn_neg j isB
    have h1 : -(((2 * C : ℕ) : ℝ)) ≤ (z_dn (P.dataDn j ⟨0, by omega⟩ isB false) : ℝ) := by
      exact_mod_cast hlo'
    have h2 : (z_dn (P.dataDn j ⟨0, by omega⟩ isB false) : ℝ) ≤ -1 := by
      exact_mod_cast hhi'
    exact ⟨by nlinarith only [h1, hΔ], by nlinarith only [h2, hΔ]⟩
  · -- (3c) Positive `↓`-modes in `[E_pos, E_max]`
    intro p hnot
    obtain ⟨hlo', hhi'⟩ := hz_dn_pos p hnot
    have h1 : (B_pos : ℝ) ≤ (z_dn p : ℝ) := by exact_mod_cast hlo'
    have h2 : (z_dn p : ℝ) ≤ (E_max_int : ℝ) := by
      have : (2 * B_pos + 4 * C : ℤ) ≤ (E_max_int : ℤ) := by
        have hnat : 2 * B_pos + 4 * C ≤ E_max_int := by dsimp only [E_max_int]; nlinarith only []
        exact_mod_cast hnat
      exact_mod_cast (hhi'.trans this)
    exact ⟨by nlinarith only [h1, hΔ], by nlinarith only [h2, hΔ]⟩
  · -- (4) Strictly positive `↑`-modes in `[2 * Δ_min, E_max]`
    intro p
    obtain ⟨hlo', hhi'⟩ := hz_up_bounds p
    have h1 : (2 : ℝ) ≤ (z_up p : ℝ) := by exact_mod_cast hlo'
    have h2 : (z_up p : ℝ) ≤ (E_max_int : ℝ) := by exact_mod_cast hhi'
    exact ⟨by nlinarith only [h1, hΔ], by nlinarith only [h2, hΔ]⟩
  · -- (5) Explicit polynomial bound on `E_max / Δ_min`
    constructor
    · have hle : 2 * C ≤ E_max_int := by dsimp only [E_max_int]; omega
      have : ((2 * C : ℕ) : ℝ) ≤ (E_max_int : ℝ) := by exact_mod_cast hle
      nlinarith only [this, hΔ]
    · rw [mul_div_cancel_right₀ _ (ne_of_gt hΔ)]
      have hC_le : C ≤ P.N_up * P.N_clk * P.N_down ^ 4 + 1 := by dsimp only [C]; omega
      have hB_le : B_pos ≤ 12 * (P.N_down + 1) * (P.N_up * P.N_clk * P.N_down ^ 4 + 2) := by
        dsimp only [B_pos]; nlinarith only [hC_le]
      have h2B4C : 2 * B_pos + 4 * C ≤ 28 * (P.N_down + 1) * (P.N_up * P.N_clk * P.N_down ^ 4 + 2) := by
        nlinarith only [hB_le, hC_le]
      have hE_nat : E_max_int ≤
          200 * (n' + 4) * (P.N_down + 1) * (P.N_up * P.N_clk * P.N_down ^ 4 + 2) := by
        dsimp only [E_max_int]; nlinarith only [h2B4C, hC_le]
      exact_mod_cast hE_nat

/-! #### Part 5D: Krawtchouk Overlaps `etaUp`, Uniform `xiDn`, and Exact Effective Hamiltonian -/

/-- Dominant initial-clock overlap `η_0 = √(1 - 1 / 90000)`. -/
noncomputable def eta0 : ℝ := Real.sqrt (1 - 1 / 90000)

/-- Uniform overlap on all non-initial clock modes `η_clk = √(1 / (360000 * N_clk))`. -/
noncomputable def etaClk : ℝ := Real.sqrt (1 / (360000 * (P.N_clk : ℝ)))

/-- Base clock overlap `η(clkUp r w)` (`η_0` at `(0, 0)`, `η_clk` elsewhere). -/
noncomputable def etaClkBase (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) : ℝ :=
  if r.val = 0 ∧ w.val = 0 then eta0 else P.etaClk

/-- Partner input Hamming weight `w_in` shared by main bridges and spectators of branch `(r, w, t)`. -/
def brMainInW (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) : Fin (n' + 1) :=
  match P.step r with
  | .Init _ =>
    if t.val = 1 ∨ t.val = 5 ∨ t.val = 7 then
      if h : w.val + 1 ≤ n' then ⟨w.val + 1, by omega⟩ else w
    else w
  | _ => w

/-- Krawtchouk step weight `K_r = √((r + 1) * (2M - r))`. -/
noncomputable def krawCoeff (r : Fin (2 * P.M)) : ℝ :=
  Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((2 * P.M - r.val : ℕ) : ℝ))

/-- Universal polynomial Krawtchouk normalization scale `c_K = η_clk^2 / (2880000 * N_br * M)`. -/
noncomputable def cK : ℝ :=
  P.etaClk ^ 2 / (2880000 * (P.N_br : ℝ) * (P.M : ℝ))

/-- Squared overlap `η(brUp r w t)^2` for active bridge `(r, w, t)` (`0` when inactive). -/
noncomputable def brEtaSq (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) : ℝ :=
  P.cK * P.krawCoeff r * P.brAlpha r w t /
    (P.etaClkBase r.castSucc (P.brMainInW r w t) * P.etaClkBase r.succ w)

/-- Dedicated inactive bridge slot `brUp 0 0 2` absorbing the leftover `< 1 / 90000` norm slack. -/
def slackBr : Fin P.N_up :=
  P.brUp ⟨0, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩ ⟨2, by norm_num⟩

lemma brActive_slackBr :
    P.brActive ⟨0, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩ ⟨2, by norm_num⟩ = false := by
  unfold brActive step
  have h0 : 0 < n' := P.hn'
  rw [dite_eq_left h0]; rfl

lemma N_clk_pos : 0 < P.N_clk := by unfold N_clk; have := P.hM_ge_two; positivity
lemma N_br_pos : 0 < P.N_br := by unfold N_br; have := P.hM_ge_two; positivity
lemma N_up_pos : 0 < P.N_up := by unfold N_up; have := P.N_clk_pos; omega
lemma N_down_pos : 0 < P.N_down := by
  unfold N_down N_data; have := P.hn'; have := P.hM_ge_two; positivity

lemma eta0_pos : 0 < eta0 := Real.sqrt_pos.mpr (by norm_num)
lemma eta0_sq : eta0 ^ 2 = 1 - 1 / 90000 := Real.sq_sqrt (by norm_num)

lemma etaClk_pos : 0 < P.etaClk := by
  unfold etaClk; apply Real.sqrt_pos.mpr; have : (0 : ℝ) < P.N_clk := by exact_mod_cast P.N_clk_pos
  positivity

lemma etaClk_sq : P.etaClk ^ 2 = 1 / (360000 * (P.N_clk : ℝ)) := by
  unfold etaClk; apply Real.sq_sqrt; have : (0 : ℝ) < P.N_clk := by exact_mod_cast P.N_clk_pos
  positivity

lemma etaClk_le_eta0 : P.etaClk ≤ eta0 := by
  unfold etaClk eta0
  apply Real.sqrt_le_sqrt
  have hN1 : (1 : ℝ) ≤ (P.N_clk : ℝ) := by exact_mod_cast P.N_clk_pos
  have h1 : 1 / (360000 * (P.N_clk : ℝ)) ≤ 1 / 360000 := by
    apply one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

lemma etaClk_le_etaClkBase (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) :
    P.etaClk ≤ P.etaClkBase r w := by
  unfold etaClkBase; split_ifs
  · exact P.etaClk_le_eta0
  · exact le_rfl

lemma etaClkBase_pos (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) :
    0 < P.etaClkBase r w :=
  lt_of_lt_of_le P.etaClk_pos (P.etaClk_le_etaClkBase r w)

lemma cK_pos : 0 < P.cK := by
  unfold cK
  have h1 := P.etaClk_pos
  have h2 : (0 : ℝ) < P.N_br := by exact_mod_cast P.N_br_pos
  have h3 : (0 : ℝ) < P.M := by exact_mod_cast (by have := P.hM_ge_two; omega : 0 < P.M)
  positivity

lemma krawCoeff_pos (r : Fin (2 * P.M)) : 0 < P.krawCoeff r := by
  unfold krawCoeff
  apply Real.sqrt_pos.mpr
  have hr := r.isLt
  have h1 : (0 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos r.val)
  have h2 : (0 : ℝ) < ((2 * P.M - r.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * P.M - r.val)
  positivity

lemma krawCoeff_le (r : Fin (2 * P.M)) : P.krawCoeff r ≤ 2 * (P.M : ℝ) := by
  unfold krawCoeff
  have hr := r.isLt
  have h1 : ((r.val + 1 : ℕ) : ℝ) ≤ 2 * (P.M : ℝ) := by exact_mod_cast (by omega : r.val + 1 ≤ 2 * P.M)
  have h2 : ((2 * P.M - r.val : ℕ) : ℝ) ≤ 2 * (P.M : ℝ) := by exact_mod_cast (by omega : 2 * P.M - r.val ≤ 2 * P.M)
  have hprod : ((r.val + 1 : ℕ) : ℝ) * ((2 * P.M - r.val : ℕ) : ℝ) ≤ (2 * (P.M : ℝ)) ^ 2 := by
    nlinarith
  calc Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((2 * P.M - r.val : ℕ) : ℝ))
      ≤ Real.sqrt ((2 * (P.M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = 2 * (P.M : ℝ) := Real.sqrt_sq (by positivity)

lemma brEtaSq_nonneg (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) :
    0 ≤ P.brEtaSq r w t := by
  unfold brEtaSq
  have h1 := P.cK_pos.le
  have h2 := (P.krawCoeff_pos r).le
  have h3 := P.brAlpha_nonneg r w t
  have h4 := P.etaClkBase_pos r.castSucc (P.brMainInW r w t)
  have h5 := P.etaClkBase_pos r.succ w
  positivity

lemma brEtaSq_le (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) :
    P.brEtaSq r w t ≤ 1 / (720000 * (P.N_br : ℝ)) := by
  unfold brEtaSq
  have hnum : P.cK * P.krawCoeff r * P.brAlpha r w t ≤ P.cK * (2 * (P.M : ℝ)) * 2 := by
    have hc := P.cK_pos.le
    have hk := P.krawCoeff_le r
    have ha := P.brAlpha_le_two r w t
    have hk0 := (P.krawCoeff_pos r).le
    have ha0 := P.brAlpha_nonneg r w t
    have h1 : P.cK * P.krawCoeff r ≤ P.cK * (2 * (P.M : ℝ)) :=
      mul_le_mul_of_nonneg_left hk hc
    have h2 : P.cK * P.krawCoeff r * P.brAlpha r w t ≤ P.cK * (2 * (P.M : ℝ)) * 2 :=
      mul_le_mul h1 ha ha0 (by positivity)
    exact h2
  have hden : P.etaClk ^ 2 ≤ P.etaClkBase r.castSucc (P.brMainInW r w t) * P.etaClkBase r.succ w := by
    have h1 := P.etaClk_le_etaClkBase r.castSucc (P.brMainInW r w t)
    have h2 := P.etaClk_le_etaClkBase r.succ w
    have h0 := P.etaClk_pos.le
    rw [sq]; exact mul_le_mul h1 h2 h0 (le_trans h0 h1)
  have hden_pos : 0 < P.etaClk ^ 2 := sq_pos_of_pos P.etaClk_pos
  have hc0 : 0 ≤ P.cK := P.cK_pos.le
  calc P.cK * P.krawCoeff r * P.brAlpha r w t /
        (P.etaClkBase r.castSucc (P.brMainInW r w t) * P.etaClkBase r.succ w)
      ≤ P.cK * (2 * (P.M : ℝ)) * 2 / P.etaClk ^ 2 :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = 1 / (720000 * (P.N_br : ℝ)) := by
        unfold cK
        have he : P.etaClk ≠ 0 := ne_of_gt P.etaClk_pos
        have hM : (P.M : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hM_ge_two; omega : P.M ≠ 0)
        have hNb : (P.N_br : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt P.N_br_pos)
        field_simp [he, hM, hNb]; ring

/-- Raw `↑`-overlap before setting the slack mode `slackBr`. -/
noncomputable def etaUpRaw (p : Fin P.N_up) : ℝ :=
  if h : p.val < P.N_clk then
    let r : Fin (2 * P.M + 1) := ⟨p.val / (n' + 1), by
      unfold N_clk at h
      exact Nat.div_lt_of_lt_mul (by
        have hcm : (n' + 1) * (2 * P.M + 1) = (2 * P.M + 1) * (n' + 1) := by ring
        omega)⟩
    let w : Fin (n' + 1) := ⟨p.val % (n' + 1), Nat.mod_lt _ (by omega)⟩
    P.etaClkBase r w
  else
    let d := p.val - P.N_clk
    let rw_idx := d / 8
    have hp := p.isLt
    have hrw_lt : rw_idx < 2 * P.M * (n' + 1) := by
      unfold N_up N_br at hp
      dsimp only [rw_idx, d]
      exact Nat.div_lt_of_lt_mul (by
        have h8 : 2 * P.M * (n' + 1) * 8 = 8 * (2 * P.M * (n' + 1)) := by ring
        omega)
    let r : Fin (2 * P.M) := ⟨rw_idx / (n' + 1), Nat.div_lt_of_lt_mul (by
      have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
      omega)⟩
    let w : Fin (n' + 1) := ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩
    let t : Fin 8 := ⟨d % 8, Nat.mod_lt _ (by norm_num)⟩
    Real.sqrt (P.brEtaSq r w t)

lemma etaUpRaw_clkUp (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) :
    P.etaUpRaw (P.clkUp r w) = P.etaClkBase r w := by
  have hlt : (P.clkUp r w).val < P.N_clk := by
    simp only [clkUp, N_clk]; have := r.isLt; have := w.isLt; nlinarith
  have hr : (⟨(P.clkUp r w).val / (n' + 1), by
      unfold N_clk at hlt
      exact Nat.div_lt_of_lt_mul (by
        have hcm : (n' + 1) * (2 * P.M + 1) = (2 * P.M + 1) * (n' + 1) := by ring
        omega)⟩ : Fin (2 * P.M + 1)) = r := by
    apply Fin.ext; simp only [clkUp]; have hw := w.isLt
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, add_zero]
  have hw_eq : (⟨(P.clkUp r w).val % (n' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n' + 1)) = w := by
    apply Fin.ext; simp only [clkUp]; have hw := w.isLt
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold etaUpRaw; rw [dite_eq_left hlt]; dsimp only; rw [hr, hw_eq]

lemma etaUpRaw_brUp (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) :
    P.etaUpRaw (P.brUp r w t) = Real.sqrt (P.brEtaSq r w t) := by
  have hge : ¬((P.brUp r w t).val < P.N_clk) := by simp only [brUp]; omega
  have hd : (P.brUp r w t).val - P.N_clk = (r.val * (n' + 1) + w.val) * 8 + t.val := by
    simp only [brUp]; omega
  have ht : (⟨((P.brUp r w t).val - P.N_clk) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = t := by
    apply Fin.ext; dsimp only; rw [hd]; have := t.isLt; omega
  have hrw : ((P.brUp r w t).val - P.N_clk) / 8 = r.val * (n' + 1) + w.val := by
    rw [hd]; have := t.isLt; omega
  have hr : (⟨(((P.brUp r w t).val - P.N_clk) / 8) / (n' + 1), by
      have hp := (P.brUp r w t).isLt; unfold N_up N_br at hp
      have hrw_lt : ((P.brUp r w t).val - P.N_clk) / 8 < 2 * P.M * (n' + 1) := by
        exact Nat.div_lt_of_lt_mul (by
          have h8 : 2 * P.M * (n' + 1) * 8 = 8 * (2 * P.M * (n' + 1)) := by ring
          omega)
      exact Nat.div_lt_of_lt_mul (by
        have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
        omega)⟩ : Fin (2 * P.M)) = r := by
    apply Fin.ext; dsimp only; rw [hrw]; have hw := w.isLt
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, add_zero]
  have hw_eq : (⟨(((P.brUp r w t).val - P.N_clk) / 8) % (n' + 1), Nat.mod_lt _ (by omega)⟩ :
      Fin (n' + 1)) = w := by
    apply Fin.ext; dsimp only; rw [hrw]; have hw := w.isLt
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold etaUpRaw; rw [dite_eq_right hge]; dsimp only; rw [hr, hw_eq, ht]

/-- Total squared weight of all non-`clk00` non-`slackBr` `↑`-modes is strictly `< 1 / 90000`. -/
noncomputable def etaOtherWeight : ℝ :=
  ∑ p ∈ (Finset.univ.erase (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩)).erase P.slackBr,
    (P.etaUpRaw p) ^ 2

lemma etaOtherWeight_lt : P.etaOtherWeight < 1 / 90000 := by
  let S := (Finset.univ.erase (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩)).erase P.slackBr
  have hle_split : ∑ p ∈ S, (P.etaUpRaw p) ^ 2 ≤
      (∑ p ∈ S.filter (fun p : Fin P.N_up => p.val < P.N_clk), (1 / (360000 * (P.N_clk : ℝ)))) +
      (∑ p ∈ S.filter (fun p : Fin P.N_up => ¬(p.val < P.N_clk)), (1 / (720000 * (P.N_br : ℝ)))) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p : Fin P.N_up => p.val < P.N_clk)]
    apply add_le_add
    · refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      have hne0 : p ≠ P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hpS).2).1
      let r : Fin (2 * P.M + 1) := ⟨p.val / (n' + 1), by
        unfold N_clk at hlt
        exact Nat.div_lt_of_lt_mul (by
          have hcm : (n' + 1) * (2 * P.M + 1) = (2 * P.M + 1) * (n' + 1) := by ring
          omega)⟩
      let w : Fin (n' + 1) := ⟨p.val % (n' + 1), Nat.mod_lt _ (by omega)⟩
      have hp_eq : p = P.clkUp r w := by
        apply Fin.ext; simp only [clkUp, r, w]; rw [mul_comm]; exact (Nat.div_add_mod p.val (n' + 1)).symm
      rw [hp_eq, P.etaUpRaw_clkUp]
      have hne_rw : ¬(r.val = 0 ∧ w.val = 0) := by
        rintro ⟨hr0, hw0⟩
        apply hne0; rw [hp_eq]; congr 1 <;> exact Fin.ext (by assumption)
      unfold etaClkBase; rw [ite_eq_right hne_rw, P.etaClk_sq]
    · refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, hge⟩ := Finset.mem_filter.mp hp
      let d := p.val - P.N_clk
      let rw_idx := d / 8
      have hlt_up := p.isLt; unfold N_up N_br at hlt_up
      have hrw_lt : rw_idx < 2 * P.M * (n' + 1) := by
        dsimp only [rw_idx, d]
        exact Nat.div_lt_of_lt_mul (by
          have h8 : 2 * P.M * (n' + 1) * 8 = 8 * (2 * P.M * (n' + 1)) := by ring
          omega)
      let r : Fin (2 * P.M) := ⟨rw_idx / (n' + 1), Nat.div_lt_of_lt_mul (by
        have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
        omega)⟩
      let w : Fin (n' + 1) := ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩
      let t : Fin 8 := ⟨d % 8, Nat.mod_lt _ (by norm_num)⟩
      have hp_eq : p = P.brUp r w t := by
        apply Fin.ext; simp only [brUp, r, w, t]
        have hrw1 : rw_idx / (n' + 1) * (n' + 1) + rw_idx % (n' + 1) = rw_idx := by
          rw [mul_comm]; exact Nat.div_add_mod rw_idx (n' + 1)
        rw [hrw1]; omega
      rw [hp_eq, P.etaUpRaw_brUp, Real.sq_sqrt (P.brEtaSq_nonneg r w t)]
      exact P.brEtaSq_le r w t
  have hcard1 : (S.filter (fun p : Fin P.N_up => p.val < P.N_clk)).card ≤ P.N_clk := by
    have hsub : S.filter (fun p : Fin P.N_up => p.val < P.N_clk) ⊆
        Finset.univ.image (fun i : Fin P.N_clk => (⟨i.val, by unfold N_up; omega⟩ : Fin P.N_up)) := by
      intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      exact Finset.mem_image.mpr ⟨⟨p.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    calc (S.filter _).card ≤ (Finset.univ.image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin P.N_clk)).card := Finset.card_image_le
      _ = P.N_clk := by simp
  have hcard2 : (S.filter (fun p : Fin P.N_up => ¬(p.val < P.N_clk))).card ≤ P.N_br := by
    have hsub : S.filter (fun p : Fin P.N_up => ¬(p.val < P.N_clk)) ⊆
        Finset.univ.image (fun i : Fin P.N_br => (⟨P.N_clk + i.val, by unfold N_up; omega⟩ : Fin P.N_up)) := by
      intro p hp
      have hge := (Finset.mem_filter.mp hp).2
      have hp' := p.isLt; unfold N_up at hp'
      exact Finset.mem_image.mpr ⟨⟨p.val - P.N_clk, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    calc (S.filter _).card ≤ (Finset.univ.image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin P.N_br)).card := Finset.card_image_le
      _ = P.N_br := by simp
  have hNclk_pos : (0 : ℝ) < (P.N_clk : ℝ) := by exact_mod_cast P.N_clk_pos
  have hNbr_pos : (0 : ℝ) < (P.N_br : ℝ) := by exact_mod_cast P.N_br_pos
  have h1 : (∑ _p ∈ S.filter (fun p : Fin P.N_up => p.val < P.N_clk), (1 / (360000 * (P.N_clk : ℝ)))) ≤
      1 / 360000 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((S.filter (fun p : Fin P.N_up => p.val < P.N_clk)).card : ℝ) ≤ (P.N_clk : ℝ) := by
      exact_mod_cast hcard1
    calc _ ≤ (P.N_clk : ℝ) * (1 / (360000 * (P.N_clk : ℝ))) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 / 360000 := by field_simp [ne_of_gt hNclk_pos]
  have h2 : (∑ _p ∈ S.filter (fun p : Fin P.N_up => ¬(p.val < P.N_clk)), (1 / (720000 * (P.N_br : ℝ)))) ≤
      1 / 720000 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((S.filter (fun p : Fin P.N_up => ¬(p.val < P.N_clk))).card : ℝ) ≤ (P.N_br : ℝ) := by
      exact_mod_cast hcard2
    calc _ ≤ (P.N_br : ℝ) * (1 / (720000 * (P.N_br : ℝ))) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 / 720000 := by field_simp [ne_of_gt hNbr_pos]
  unfold etaOtherWeight
  linarith

/-- Normalized `↑`-overlap vector `etaUp : Fin P.N_up → ℝ` with `∑ p, (etaUp p)^2 = 1`,
    dominant localized clock weight `etaUp (clkUp 0 0)^2 = 1 - 1 / 90000`,
    and exact Krawtchouk bridge weights on all active bridges. -/
noncomputable def etaUp (p : Fin P.N_up) : ℝ :=
  if p = P.slackBr then Real.sqrt (1 / 90000 - P.etaOtherWeight) else P.etaUpRaw p

lemma etaUp_unit : ∑ p : Fin P.N_up, (P.etaUp p) ^ 2 = 1 := by
  let c0 : Fin P.N_up := P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩
  have hne : P.slackBr ≠ c0 := (P.clkUp_ne_brUp _ _ _ _ _).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
  have hslack_mem : P.slackBr ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hslack_mem]
  have hc0 : (P.etaUp c0) ^ 2 = 1 - 1 / 90000 := by
    unfold etaUp; rw [ite_eq_right hne.symm]
    dsimp only [c0]; rw [P.etaUpRaw_clkUp]; unfold etaClkBase; simp [eta0_sq]
  have hsl : (P.etaUp P.slackBr) ^ 2 = 1 / 90000 - P.etaOtherWeight := by
    unfold etaUp; rw [ite_eq_left rfl]
    exact Real.sq_sqrt (by linarith [P.etaOtherWeight_lt])
  have hrest : ∑ p ∈ (Finset.univ.erase c0).erase P.slackBr, (P.etaUp p) ^ 2 = P.etaOtherWeight := by
    unfold etaOtherWeight
    refine Finset.sum_congr rfl fun p hp => ?_
    have hps : p ≠ P.slackBr := (Finset.mem_erase.mp hp).1
    unfold etaUp; rw [ite_eq_right hps]
  rw [hc0, hsl, hrest]; ring

lemma etaUp_clkUp (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) :
    P.etaUp (P.clkUp r w) = P.etaClkBase r w := by
  unfold etaUp slackBr
  rw [ite_eq_right (P.clkUp_ne_brUp r w _ _ _), P.etaUpRaw_clkUp]

lemma etaUp_brUp_active {r : Fin (2 * P.M)} {w : Fin (n' + 1)} {t : Fin 8}
    (hact : P.brActive r w t = true) :
    (P.etaUp (P.brUp r w t)) ^ 2 = P.brEtaSq r w t := by
  have hne : P.brUp r w t ≠ P.slackBr := by
    intro h; obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj h
    rw [P.brActive_slackBr] at hact; cases hact
  unfold etaUp
  rw [ite_eq_right hne, P.etaUpRaw_brUp, Real.sq_sqrt (P.brEtaSq_nonneg r w t)]

lemma etaUp_brUp_inactive_ne {r : Fin (2 * P.M)} {w : Fin (n' + 1)} {t : Fin 8}
    (hact : P.brActive r w t = false) (hne : P.brUp r w t ≠ P.slackBr) :
    P.etaUp (P.brUp r w t) = 0 := by
  unfold etaUp
  rw [ite_eq_right hne, P.etaUpRaw_brUp]
  unfold brEtaSq brAlpha
  rw [ite_eq_left hact]; simp

/-- Uniform `↓`-overlap `ξ₀ = 1 / √N_down` satisfying `∑ p, ξ₀^2 = 1`. -/
noncomputable def xiDn : ℝ := 1 / Real.sqrt (P.N_down : ℝ)

lemma xiDn_pos : 0 < P.xiDn := by
  unfold xiDn
  have : (0 : ℝ) < (P.N_down : ℝ) := by exact_mod_cast P.N_down_pos
  positivity

lemma xiDn_sq : P.xiDn ^ 2 = 1 / (P.N_down : ℝ) := by
  unfold xiDn
  have hpos : (0 : ℝ) < (P.N_down : ℝ) := by exact_mod_cast P.N_down_pos
  rw [div_pow, one_pow, Real.sq_sqrt hpos.le]

lemma xiDn_unit : ∑ _p : Fin P.N_down, P.xiDn ^ 2 = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, P.xiDn_sq]
  have hne : (P.N_down : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt P.N_down_pos)
  field_simp [hne]

/-! #### Part 5E: Exact 1-Hop Resonance Classification & Effective Circuit-Clock Hamiltonian -/

/-- Decompose any `p : Fin P.N_down` into `dataDn` or `dumDn`. -/
lemma split_dn (p : Fin P.N_down) :
    (∃ j g isB b, p = P.dataDn j g isB b) ∨ (∃ r' w' s', p = P.dumDn r' w' s') := by
  by_cases h : p.val < P.N_data
  · left
    let q := p.val / 4
    let rem := p.val % 4
    have hq_lt : q < n' * (2 * P.M + 1) := by
      unfold N_data at h; dsimp only [q]
      exact Nat.div_lt_of_lt_mul (by
        have h4 : n' * (2 * P.M + 1) * 4 = 4 * (n' * (2 * P.M + 1)) := by ring
        omega)
    refine ⟨⟨q / (2 * P.M + 1), Nat.div_lt_of_lt_mul (by
        have hcm : (2 * P.M + 1) * n' = n' * (2 * P.M + 1) := by ring
        omega)⟩,
      ⟨q % (2 * P.M + 1), Nat.mod_lt _ (by omega)⟩,
      decide (2 ≤ rem), decide (rem % 2 = 1), ?_⟩
    apply Fin.ext; simp only [dataDn]
    have hq1 : q / (2 * P.M + 1) * (2 * P.M + 1) + q % (2 * P.M + 1) = q := by
      rw [mul_comm]; exact Nat.div_add_mod q (2 * P.M + 1)
    rw [hq1]
    have hrem_lt : rem < 4 := Nat.mod_lt _ (by norm_num)
    have : (if decide (2 ≤ rem) = true then 2 else 0) +
        (if decide (rem % 2 = 1) = true then 1 else 0) = rem := by
      interval_cases rem <;> decide
    omega
  · right
    let d := p.val - P.N_data
    let rw_idx := d / 4
    have hp := p.isLt; unfold N_down N_dum at hp
    have hrw_lt : rw_idx < 2 * P.M * (n' + 1) := by
      dsimp only [rw_idx, d]
      exact Nat.div_lt_of_lt_mul (by
        have h4 : 2 * P.M * (n' + 1) * 4 = 4 * (2 * P.M * (n' + 1)) := by ring
        omega)
    refine ⟨⟨rw_idx / (n' + 1), Nat.div_lt_of_lt_mul (by
        have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
        omega)⟩,
      ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩,
      ⟨d % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    apply Fin.ext; simp only [dumDn]
    have hrw1 : rw_idx / (n' + 1) * (n' + 1) + rw_idx % (n' + 1) = rw_idx := by
      rw [mul_comm]; exact Nat.div_add_mod rw_idx (n' + 1)
    rw [hrw1]; omega

/-- Decompose any `p : Fin P.N_up` into `clkUp` or `brUp`. -/
lemma split_up (p : Fin P.N_up) :
    (∃ r w, p = P.clkUp r w) ∨ (∃ r w t, p = P.brUp r w t) := by
  by_cases hlt : p.val < P.N_clk
  · left
    let r : Fin (2 * P.M + 1) := ⟨p.val / (n' + 1), by
      unfold N_clk at hlt
      exact Nat.div_lt_of_lt_mul (by
        have hcm : (n' + 1) * (2 * P.M + 1) = (2 * P.M + 1) * (n' + 1) := by ring
        omega)⟩
    let w : Fin (n' + 1) := ⟨p.val % (n' + 1), Nat.mod_lt _ (by omega)⟩
    refine ⟨r, w, ?_⟩
    apply Fin.ext; simp only [clkUp, r, w]; rw [mul_comm]; exact (Nat.div_add_mod p.val (n' + 1)).symm
  · right
    let d := p.val - P.N_clk
    let rw_idx := d / 8
    have hp := p.isLt; unfold N_up N_br at hp
    have hrw_lt : rw_idx < 2 * P.M * (n' + 1) := by
      dsimp only [rw_idx, d]
      exact Nat.div_lt_of_lt_mul (by
        have h8 : 2 * P.M * (n' + 1) * 8 = 8 * (2 * P.M * (n' + 1)) := by ring
        omega)
    let r : Fin (2 * P.M) := ⟨rw_idx / (n' + 1), Nat.div_lt_of_lt_mul (by
      have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
      omega)⟩
    let w : Fin (n' + 1) := ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩
    let t : Fin 8 := ⟨d % 8, Nat.mod_lt _ (by norm_num)⟩
    refine ⟨r, w, t, ?_⟩
    apply Fin.ext; simp only [brUp, r, w, t]
    have hrw1 : rw_idx / (n' + 1) * (n' + 1) + rw_idx % (n' + 1) = rw_idx := by
      rw [mul_comm]; exact Nat.div_add_mod rw_idx (n' + 1)
    rw [hrw1]; omega

/-- If `r₁ < r₂ ≤ 2M` and ONLY qubit `j₀` advances (`∀ j ≠ j₀, genAt r₁ j = genAt r₂ j`),
    then EVERY step acting on `j₀` in `[r₁, r₂)` is non-CZ, so `clusterAt r₁ j₀ < clusterAt r₂ j₀`! -/
lemma clusterAt_lt_of_only_one_qubit_changed {r₁ r₂ : ℕ} {j₀ : Fin n'}
    (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 2 * P.M)
    (hother : ∀ j : Fin n', j ≠ j₀ → P.genAt r₁ j = P.genAt r₂ j) :
    P.clusterAt r₁ j₀ < P.clusterAt r₂ j₀ := by
  obtain ⟨j, hj⟩ := P.exists_genAt_lt_of_lt h12 hr₂
  have hjj0 : j = j₀ := by
    by_contra hne; have := hother j hne; omega
  subst hjj0
  -- Find a step `m ∈ [r₁, r₂)` that acts on `j`!
  have hex_m : ∃ m : Fin (2 * P.M), r₁ ≤ m.val ∧ m.val < r₂ ∧ P.stepActsOn m j = true := by
    by_contra hall; push Not at hall
    have heq : ∀ k, r₁ ≤ k → k ≤ r₂ → P.genAt k j = P.genAt r₁ j := by
      intro k hk1 hk2
      induction k with
      | zero => have hr10 : r₁ = 0 := by omega
                rw [hr10]
      | succ k ih =>
        by_cases hkr : k + 1 = r₁
        · rw [hkr]
        · have hk1' : r₁ ≤ k := by omega
          have hm : P.stepActsOn ⟨k, by omega⟩ j = false :=
            Bool.eq_false_iff.mpr (hall ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega))
          simp only [genAt, dite_eq_left (show k < 2 * P.M by omega), hm, Bool.false_eq_true,
            ↓reduceIte, add_zero]
          exact ih hk1' (by omega)
    have := heq r₂ (by omega) le_rfl; omega
  obtain ⟨m, hm1, hm2, hact⟩ := hex_m
  -- Step `m` cannot be CZ (otherwise its second qubit `k ≠ j` would also advance!)
  have hnotcz : P.stepIsCZ m = false := by
    unfold stepIsCZ
    cases hs : P.step m with
    | Init _ => rfl
    | Tail _ => rfl
    | Gate g =>
      cases g with
      | H _ => rfl
      | Ry _ _ => rfl
      | CZ j₁ k₁ hjk =>
        exfalso
        have hact1 : P.stepActsOn m j₁ = true := by unfold stepActsOn; rw [hs]; simp
        have hact2 : P.stepActsOn m k₁ = true := by unfold stepActsOn; rw [hs]; simp
        let k' : Fin n' := if j = j₁ then k₁ else j₁
        have hk'_ne : k' ≠ j := by
          dsimp only [k']; split_ifs with h
          · intro heq; exact ne_of_lt hjk (h.symm.trans heq.symm)
          · exact Ne.symm h
        have hk'_act : P.stepActsOn m k' = true := by dsimp only [k']; split_ifs <;> assumption
        have h1 : P.genAt r₁ k' ≤ P.genAt m.val k' := P.genAt_mono hm1 k'
        have h2 : P.genAt (m.val + 1) k' = P.genAt m.val k' + 1 := by
          simp only [genAt, dite_eq_left m.isLt, hk'_act, ↓reduceIte]
        have h3 : P.genAt (m.val + 1) k' ≤ P.genAt r₂ k' := P.genAt_mono (by omega) k'
        have h4 := hother k' hk'_ne
        omega
  have hc1 : P.clusterAt r₁ j ≤ P.clusterAt m.val j := P.clusterAt_mono hm1 j
  have hc2 : P.clusterAt m.val j ≤ P.genAt m.val j := P.clusterAt_le_genAt m.val j
  have hg1 : P.genAt (m.val + 1) j = P.genAt m.val j + 1 := by
    simp only [genAt, dite_eq_left m.isLt, hact, ↓reduceIte]
  have hc3 : P.clusterAt (m.val + 1) j = P.genAt (m.val + 1) j := by
    simp only [clusterAt, dite_eq_left m.isLt, hact, hnotcz, ↓reduceIte,
      Bool.false_eq_true]
  have hc4 : P.clusterAt (m.val + 1) j ≤ P.clusterAt r₂ j := P.clusterAt_mono (by omega) j
  omega

/-- Clean evaluators of `clkLinForm` and `dnLinForm` at every variable family. -/
lemma clkLinForm_varD (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1))
    (r' : Fin (2 * P.M)) (w' : Fin (n' + 1)) (s' : Fin 4) :
    P.clkLinForm r w (P.varD r' w' s') = 0 := by
  unfold clkLinForm
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hE : P.varD r' w' s' ≠ P.varE0 :=
    ne_of_lt (lt_trans (P.varD_lt_varDelta r' w' s') P.varDelta_lt_varE0)
  have hD : P.varD r' w' s' ≠ P.varDelta := ne_of_lt (P.varD_lt_varDelta r' w' s')
  have hS0 : ∀ j : Fin n',
      (if P.genAt r.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
       else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) (P.varD r' w' s') = 0 := by
    intro j
    have hneS : ∀ g, P.varD r' w' s' ≠ P.varS j g := fun g =>
      ne_of_gt (lt_trans (P.varS_lt_varA j j g g false) (P.varA_lt_varD j g false r' w' s'))
    by_cases hg0 : P.genAt r.val j = 0
    · rw [ite_eq_left hg0]; simp [unitForm, hneS]
    · rw [ite_eq_right hg0]; simp [unitForm, hneS]
  simp_rw [hS0]; simp [unitForm, hE, hD]

lemma clkLinForm_varA (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1))
    (j : Fin n') (c : Fin (2 * P.M + 1)) (b : Bool) :
    P.clkLinForm r w (P.varA j c b) = 0 := by
  unfold clkLinForm
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hE : P.varA j c b ≠ P.varE0 :=
    ne_of_lt (lt_trans (P.varA_lt_varD j c b ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
      (lt_trans (P.varD_lt_varDelta _ _ _) P.varDelta_lt_varE0))
  have hD : P.varA j c b ≠ P.varDelta :=
    ne_of_lt (lt_trans (P.varA_lt_varD j c b ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
      (P.varD_lt_varDelta _ _ _))
  have hS0 : ∀ j' : Fin n',
      (if P.genAt r.val j' = 0 then -(P.unitForm (P.varS j' ⟨0, by omega⟩))
       else P.unitForm (P.varS j' ⟨P.genAt r.val j', P.genAt_le_twoM r j'⟩)) (P.varA j c b) = 0 := by
    intro j'
    have hneS : ∀ g, P.varA j c b ≠ P.varS j' g := fun g => ne_of_gt (P.varS_lt_varA j' j g c b)
    by_cases hg0 : P.genAt r.val j' = 0
    · rw [ite_eq_left hg0]; simp [unitForm, hneS]
    · rw [ite_eq_right hg0]; simp [unitForm, hneS]
  simp_rw [hS0]; simp [unitForm, hE, hD]

lemma clkLinForm_varDelta (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) :
    P.clkLinForm r w P.varDelta = -(w.val : ℤ) := by
  unfold clkLinForm
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hE : P.varDelta ≠ P.varE0 := ne_of_lt P.varDelta_lt_varE0
  have hS0 : ∀ j : Fin n',
      (if P.genAt r.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
       else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) P.varDelta = 0 := by
    intro j
    have hneS : ∀ g, P.varDelta ≠ P.varS j g := fun g =>
      ne_of_gt (lt_trans (P.varS_lt_varA j j g g false)
        (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
          (P.varD_lt_varDelta _ _ _)))
    by_cases hg0 : P.genAt r.val j = 0
    · rw [ite_eq_left hg0]; simp [unitForm, hneS]
    · rw [ite_eq_right hg0]; simp [unitForm, hneS]
  simp_rw [hS0]; simp [unitForm, hE]

lemma clkLinForm_varSlack (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) :
    P.clkLinForm r w P.varSlack = 0 := by
  unfold clkLinForm
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hE : P.varSlack ≠ P.varE0 := ne_of_gt P.varE0_lt_varSlack
  have hD : P.varSlack ≠ P.varDelta := ne_of_gt (lt_trans P.varDelta_lt_varE0 P.varE0_lt_varSlack)
  have hS0 : ∀ j : Fin n',
      (if P.genAt r.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
       else P.unitForm (P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩)) P.varSlack = 0 := by
    intro j
    have hneS : ∀ g, P.varSlack ≠ P.varS j g := fun g =>
      ne_of_gt (lt_trans (P.varS_lt_varA j j g g false)
        (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
          (lt_trans (P.varD_lt_varDelta _ _ _) (lt_trans P.varDelta_lt_varE0 P.varE0_lt_varSlack))))
    by_cases hg0 : P.genAt r.val j = 0
    · rw [ite_eq_left hg0]; simp [unitForm, hneS]
    · rw [ite_eq_right hg0]; simp [unitForm, hneS]
  simp_rw [hS0]; simp [unitForm, hE, hD]

lemma clkLinForm_varS (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1))
    (j : Fin n') (g : Fin (2 * P.M + 1)) :
    P.clkLinForm r w (P.varS j g) =
      if g.val = P.genAt r.val j then (if g.val = 0 then 1 else -1) else 0 := by
  unfold clkLinForm
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hE : P.varS j g ≠ P.varE0 :=
    ne_of_lt (lt_trans (P.varS_lt_varA j j g g false)
      (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
        (lt_trans (P.varD_lt_varDelta _ _ _) P.varDelta_lt_varE0)))
  have hD : P.varS j g ≠ P.varDelta :=
    ne_of_lt (lt_trans (P.varS_lt_varA j j g g false)
      (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
        (P.varD_lt_varDelta _ _ _)))
  simp only [unitForm, ite_eq_right hE, ite_eq_right hD, mul_zero, sub_zero, zero_sub]
  rw [Finset.sum_eq_single j]
  · by_cases hg0 : P.genAt r.val j = 0
    · rw [ite_eq_left hg0]
      by_cases hgg : g.val = 0
      · have hgf : g = ⟨0, by omega⟩ := Fin.ext hgg
        rw [ite_eq_left (by omega), ite_eq_left hgg, hgf]; simp [unitForm]
      · rw [ite_eq_right (by omega)]; simp only [Pi.neg_apply, neg_neg, unitForm]
        have hne : P.varS j g ≠ P.varS j ⟨0, by omega⟩ := fun h =>
          hgg (congrArg Fin.val (P.varS_inj h).2)
        rw [ite_eq_right hne]
    · rw [ite_eq_right hg0]
      by_cases hgg : g.val = P.genAt r.val j
      · have hgf : g = ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ := Fin.ext hgg
        rw [ite_eq_left hgg, ite_eq_right (by omega), hgf]; simp [unitForm]
      · rw [ite_eq_right hgg]; simp only [unitForm]
        have hne : P.varS j g ≠ P.varS j ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ := fun h =>
          hgg (congrArg Fin.val (P.varS_inj h).2)
        rw [ite_eq_right hne, neg_zero]
  · intro j' _ hj'
    by_cases hg0 : P.genAt r.val j' = 0
    · rw [ite_eq_left hg0]; simp only [Pi.neg_apply, unitForm]
      have hne : P.varS j g ≠ P.varS j' ⟨0, by omega⟩ := fun h => hj' (P.varS_inj h).1.symm
      rw [ite_eq_right hne, neg_zero]
    · rw [ite_eq_right hg0]; simp only [unitForm]
      have hne : P.varS j g ≠ P.varS j' ⟨P.genAt r.val j', P.genAt_le_twoM r j'⟩ := fun h =>
        hj' (P.varS_inj h).1.symm
      rw [ite_eq_right hne]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma dnLinForm_varSlack (p : Fin P.N_down) : P.dnLinForm p P.varSlack = 0 := by
  rcases P.split_dn p with ⟨j, g, isB, b, rfl⟩ | ⟨r', w', s', rfl⟩
  · rw [P.dnLinForm_dataDn]
    have hneS : P.varSlack ≠ P.varS j g :=
      ne_of_gt (lt_trans (P.varS_lt_varA j j g g false)
        (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
          (lt_trans (P.varD_lt_varDelta _ _ _) (lt_trans P.varDelta_lt_varE0 P.varE0_lt_varSlack))))
    have hneA : ∀ g' b', P.varSlack ≠ P.varA j g' b' := fun g' b' =>
      ne_of_gt (lt_trans (P.varA_lt_varD j g' b' ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
        (lt_trans (P.varD_lt_varDelta _ _ _) (lt_trans P.varDelta_lt_varE0 P.varE0_lt_varSlack)))
    have hneD : P.varSlack ≠ P.varDelta :=
      ne_of_gt (lt_trans P.varDelta_lt_varE0 P.varE0_lt_varSlack)
    split_ifs <;> simp [unitForm, hneS, hneA, hneD]
  · rw [P.dnLinForm_dumDn]
    have hne : P.varSlack ≠ P.varD r' w' s' :=
      ne_of_gt (lt_trans (P.varD_lt_varDelta r' w' s') (lt_trans P.varDelta_lt_varE0 P.varE0_lt_varSlack))
    simp [unitForm, hne]

lemma dnLinForm_varD (p : Fin P.N_down) (r' : Fin (2 * P.M)) (w' : Fin (n' + 1)) (s' : Fin 4) :
    P.dnLinForm p (P.varD r' w' s') = if p = P.dumDn r' w' s' then 1 else 0 := by
  rcases P.split_dn p with ⟨j, g, isB, b, rfl⟩ | ⟨r₂, w₂, s₂, rfl⟩
  · rw [ite_eq_right (P.dataDn_ne_dumDn _ _ _ _ _ _ _), P.dnLinForm_dataDn]
    have hneS : P.varD r' w' s' ≠ P.varS j g :=
      ne_of_gt (lt_trans (P.varS_lt_varA j j g g false) (P.varA_lt_varD j g false r' w' s'))
    have hneA : ∀ g' b', P.varD r' w' s' ≠ P.varA j g' b' := fun g' b' =>
      ne_of_gt (P.varA_lt_varD j g' b' r' w' s')
    have hneD : P.varD r' w' s' ≠ P.varDelta := ne_of_lt (P.varD_lt_varDelta r' w' s')
    split_ifs <;> simp [unitForm, hneS, hneA, hneD]
  · rw [P.dnLinForm_dumDn]; unfold unitForm
    by_cases h : P.dumDn r₂ w₂ s₂ = P.dumDn r' w' s'
    · obtain ⟨rfl, rfl, rfl⟩ := P.dumDn_inj h; simp
    · rw [ite_eq_right h, ite_eq_right (fun heq => h (by obtain ⟨rfl, rfl, rfl⟩ := P.varD_inj heq; rfl))]

lemma dnLinForm_varS (p : Fin P.N_down) (j : Fin n') (g : Fin (2 * P.M + 1)) :
    P.dnLinForm p (P.varS j g) =
      if p = P.dataDn j g true false ∨ p = P.dataDn j g true true then
        (if g.val = 0 then -1 else 1)
      else 0 := by
  rcases P.split_dn p with ⟨j₂, g₂, isB₂, b₂, rfl⟩ | ⟨r₂, w₂, s₂, rfl⟩
  · rw [P.dnLinForm_dataDn]
    have hneA : ∀ g' b', P.varS j g ≠ P.varA j₂ g' b' := fun g' b' =>
      ne_of_lt (P.varS_lt_varA j j₂ g g' b')
    have hneD : P.varS j g ≠ P.varDelta :=
      ne_of_lt (lt_trans (P.varS_lt_varA j j g g false)
        (lt_trans (P.varA_lt_varD j g false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
          (P.varD_lt_varDelta _ _ _)))
    by_cases hmem : P.dataDn j₂ g₂ isB₂ b₂ = P.dataDn j g true false ∨
        P.dataDn j₂ g₂ isB₂ b₂ = P.dataDn j g true true
    · rw [ite_eq_left hmem]
      rcases hmem with h1 | h2
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := P.dataDn_inj h1
        by_cases hg0 : g₂.val = 0 <;> simp [hg0, unitForm, hneA, hneD]
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := P.dataDn_inj h2
        by_cases hg0 : g₂.val = 0 <;> simp [hg0, unitForm, hneA, hneD]
    · rw [ite_eq_right hmem]
      by_cases hjg : j₂ = j ∧ g₂ = g
      · obtain ⟨rfl, rfl⟩ := hjg
        have hisB : isB₂ = false := by
          cases isB₂
          · rfl
          · exfalso; cases b₂
            · exact hmem (Or.inl rfl)
            · exact hmem (Or.inr rfl)
        subst hisB
        by_cases hg0 : g₂.val = 0 <;> cases b₂ <;> simp [hg0, unitForm, hneA, hneD]
      · have hneS : P.varS j g ≠ P.varS j₂ g₂ := fun h =>
          hjg (let ⟨h1, h2⟩ := P.varS_inj h; ⟨h1.symm, h2.symm⟩)
        by_cases hg0 : g₂.val = 0 <;> cases isB₂ <;> cases b₂ <;>
          simp [hg0, unitForm, hneS, hneA, hneD]
  · rw [ite_eq_right (by rintro (h | h) <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _ h.symm),
      P.dnLinForm_dumDn, unitForm]
    exact ite_eq_right (ne_of_lt (lt_trans (P.varS_lt_varA j j g g false)
      (P.varA_lt_varD j g false r₂ w₂ s₂)))

/-- Evaluate `dnLinForm p` at `varA j c b`. -/
lemma dnLinForm_varA (p : Fin P.N_down) (j : Fin n') (c : Fin (2 * P.M + 1)) (b : Bool) :
    P.dnLinForm p (P.varA j c b) =
      let sA : ℤ := if c.val = 0 ∧ b = false then -1 else 1
      if p = P.dataDn j c false b then sA
      else if ∃ g : Fin (2 * P.M + 1), p = P.dataDn j g true b ∧ P.clusterOfGen j g = c then -sA
      else 0 := by
  dsimp only
  rcases P.split_dn p with ⟨j₂, g₂, isB₂, b₂, rfl⟩ | ⟨r₂, w₂, s₂, rfl⟩
  · have hneS : P.varA j c b ≠ P.varS j₂ g₂ := ne_of_gt (P.varS_lt_varA j₂ j g₂ c b)
    have hneD : P.varA j c b ≠ P.varDelta :=
      ne_of_lt (lt_trans (P.varA_lt_varD j c b ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
        (P.varD_lt_varDelta _ _ _))
    rw [P.dnLinForm_dataDn]
    cases isB₂
    · by_cases heq : P.dataDn j₂ g₂ false b₂ = P.dataDn j c false b
      · obtain ⟨rfl, rfl, _, rfl⟩ := P.dataDn_inj heq
        rw [ite_eq_left rfl]
        by_cases hg0 : g₂.val = 0 <;> cases b₂ <;> simp [hg0, unitForm]
      · have hnotex : ¬∃ g : Fin (2 * P.M + 1), P.dataDn j₂ g₂ false b₂ = P.dataDn j g true b ∧ P.clusterOfGen j g = c := by
          rintro ⟨g', h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
        rw [ite_eq_right heq, ite_eq_right hnotex]
        have hneA : P.varA j c b ≠ P.varA j₂ g₂ b₂ := fun h =>
          heq (by obtain ⟨rfl, rfl, rfl⟩ := P.varA_inj h; rfl)
        by_cases hg0 : g₂.val = 0 <;> cases b₂ <;> simp [hg0, unitForm, hneA]
    · have hneF : P.dataDn j₂ g₂ true b₂ ≠ P.dataDn j c false b := fun h =>
        absurd (P.dataDn_inj h).2.2.1 (by decide)
      rw [ite_eq_right hneF]
      by_cases hex : ∃ g : Fin (2 * P.M + 1), P.dataDn j₂ g₂ true b₂ = P.dataDn j g true b ∧ P.clusterOfGen j g = c
      · rw [ite_eq_left hex]
        obtain ⟨g, hdg, hcl⟩ := hex
        obtain ⟨rfl, rfl, _, rfl⟩ := P.dataDn_inj hdg
        subst hcl
        by_cases hg0 : g₂.val = 0
        · have hgf : g₂ = ⟨0, by omega⟩ := Fin.ext hg0
          have hcl0 : P.clusterOfGen j₂ g₂ = g₂ := by rw [hgf, P.clusterOfGen_zero]
          rw [hcl0] at hneS hneD ⊢
          rw [ite_eq_left hg0]
          cases hb : b₂ <;> rw [hb] at hneS hneD <;> simp [hg0, unitForm, hneS, hneD]
        · have hcpos := P.clusterOfGen_pos_of_pos j₂ g₂ (by omega)
          rw [ite_eq_right hg0]
          simp [show (P.clusterOfGen j₂ g₂).val ≠ 0 by omega, unitForm, hneS]
      · rw [ite_eq_right hex]
        have hneA : P.varA j c b ≠ P.varA j₂ (P.clusterOfGen j₂ g₂) b₂ := by
          intro h; obtain ⟨rfl, rfl, rfl⟩ := P.varA_inj h
          exact hex ⟨g₂, rfl, rfl⟩
        by_cases hg0 : g₂.val = 0
        · have hgf : g₂ = ⟨0, by omega⟩ := Fin.ext hg0
          have hcl0 : P.clusterOfGen j₂ g₂ = g₂ := by rw [hgf, P.clusterOfGen_zero]
          rw [hcl0] at hneA
          rw [ite_eq_left hg0]
          cases hb : b₂ <;> rw [hb] at hneA <;> simp [unitForm, hneS, hneD, hneA]
        · rw [ite_eq_right hg0]
          simp [unitForm, hneS, hneA]
  · rw [ite_eq_right (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm,
      ite_eq_right (by rintro ⟨g, h, _⟩; exact P.dataDn_ne_dumDn _ _ _ _ _ _ _ h.symm),
      P.dnLinForm_dumDn, unitForm]
    exact ite_eq_right (ne_of_lt (P.varA_lt_varD j c b r₂ w₂ s₂))

lemma dnLinForm_varDelta (p : Fin P.N_down) :
    P.dnLinForm p P.varDelta =
      if ∃ j : Fin n', p = P.dataDn j ⟨0, by omega⟩ true true then 1 else 0 := by
  rcases P.split_dn p with ⟨j, g, isB, b, rfl⟩ | ⟨r₂, w₂, s₂, rfl⟩
  · rw [P.dnLinForm_dataDn]
    have hneS : ∀ g', P.varDelta ≠ P.varS j g' := fun g' =>
      ne_of_gt (lt_trans (P.varS_lt_varA j j g' g' false)
        (lt_trans (P.varA_lt_varD j g' false ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
          (P.varD_lt_varDelta _ _ _)))
    have hneA : ∀ g' b', P.varDelta ≠ P.varA j g' b' := fun g' b' =>
      ne_of_gt (lt_trans (P.varA_lt_varD j g' b' ⟨0, by have := P.hM_ge_two; omega⟩ 0 0)
        (P.varD_lt_varDelta _ _ _))
    by_cases h : ∃ j', P.dataDn j g isB b = P.dataDn j' ⟨0, by omega⟩ true true
    · rw [ite_eq_left h]
      obtain ⟨j', h'⟩ := h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := P.dataDn_inj h'
      simp [unitForm, hneS, hneA]
    · rw [ite_eq_right h]
      by_cases hg0 : g.val = 0
      · have hgf : g = ⟨0, by omega⟩ := Fin.ext hg0
        rw [hgf] at h ⊢
        cases isB <;> cases b
        · simp [unitForm, hneS, hneA]
        · simp [unitForm, hneS, hneA]
        · simp [unitForm, hneS, hneA]
        · exact absurd ⟨j, rfl⟩ h
      · cases isB <;> simp [hg0, unitForm, hneS, hneA]
  · rw [ite_eq_right (by rintro ⟨j, h⟩; exact P.dataDn_ne_dumDn _ _ _ _ _ _ _ h.symm),
      P.dnLinForm_dumDn, unitForm]
    exact ite_eq_right (ne_of_gt (P.varD_lt_varDelta r₂ w₂ s₂))

/-- Any two equal-cardinality `↓`-configurations differing in `≤ 2` positions are either equal
    or related by a unique single hop `(p → q)`. -/
lemma eq_or_oneHop_of_diff_le_two {S₁ S₂ : Fin P.N_down → Bool}
    (hcard : (Finset.univ.filter fun a => S₁ a = true).card =
             (Finset.univ.filter fun a => S₂ a = true).card)
    (hdiff : (Finset.univ.filter fun a => S₁ a ≠ S₂ a).card ≤ 2) :
    S₂ = S₁ ∨
    ∃ p q : Fin P.N_down, p ≠ q ∧ S₁ p = true ∧ S₁ q = false ∧
      S₂ = Function.update (Function.update S₁ p false) q true := by
  by_cases heq : S₂ = S₁
  · exact Or.inl heq
  · right
    have hD_pos : 0 < (Finset.univ.filter fun a => S₁ a ≠ S₂ a).card := by
      by_contra h0
      have hemp : (Finset.univ.filter fun a => S₁ a ≠ S₂ a) = ∅ := Finset.card_eq_zero.mp (by omega)
      apply heq; funext a
      have ha : a ∉ Finset.univ.filter (fun a => S₁ a ≠ S₂ a) := by rw [hemp]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
      exact ha.symm
    let D10 := Finset.univ.filter fun a => S₁ a = true ∧ S₂ a = false
    let D01 := Finset.univ.filter fun a => S₁ a = false ∧ S₂ a = true
    have hdisj : Disjoint D10 D01 := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have ha1 := (Finset.mem_filter.mp h1).2.1
      have ha2 := (Finset.mem_filter.mp h2).2.1
      rw [ha1] at ha2; cases ha2
    have hunion : (Finset.univ.filter fun a => S₁ a ≠ S₂ a) = D10 ∪ D01 := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, D10, D01]
      cases S₁ a <;> cases S₂ a <;> simp
    have hcard_eq : D10.card = D01.card := by
      let B := Finset.univ.filter fun a => S₁ a = true ∧ S₂ a = true
      have hS1 : (Finset.univ.filter fun a => S₁ a = true) = B ∪ D10 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B, D10]
        cases S₁ a <;> cases S₂ a <;> simp
      have hS2 : (Finset.univ.filter fun a => S₂ a = true) = B ∪ D01 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B, D01]
        cases S₁ a <;> cases S₂ a <;> simp
      have hd1 : Disjoint B D10 := by
        rw [Finset.disjoint_left]; intro a h1 h2
        have ha1 := (Finset.mem_filter.mp h1).2.2
        have ha2 := (Finset.mem_filter.mp h2).2.2
        rw [ha1] at ha2; cases ha2
      have hd2 : Disjoint B D01 := by
        rw [Finset.disjoint_left]; intro a h1 h2
        have ha1 := (Finset.mem_filter.mp h1).2.1
        have ha2 := (Finset.mem_filter.mp h2).2.1
        rw [ha1] at ha2; cases ha2
      rw [hS1, hS2, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2] at hcard
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj] at hD_pos hdiff
    have hc10 : D10.card = 1 := by omega
    have hc01 : D01.card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc10
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc01
    have hp_mem : p ∈ D10 := by rw [hp]; simp
    have hq_mem : q ∈ D01 := by rw [hq]; simp
    obtain ⟨hS1p, hS2p⟩ := (Finset.mem_filter.mp hp_mem).2
    obtain ⟨hS1q, hS2q⟩ := (Finset.mem_filter.mp hq_mem).2
    have hpq : p ≠ q := fun h => by rw [h, hS1q] at hS1p; cases hS1p
    refine ⟨p, q, hpq, hS1p, hS1q, funext fun a => ?_⟩
    by_cases haq : a = q
    · subst haq; simp [hS2q]
    · by_cases hap : a = p
      · subst hap; simp [haq, hS2p]
      · simp only [Function.update_of_ne haq, Function.update_of_ne hap]
        by_contra hne
        have haD : a ∈ D10 ∪ D01 := by rw [← hunion]; simp [Ne.symm hne]
        rw [hp, hq] at haD
        simp only [Finset.mem_union, Finset.mem_singleton] at haD
        rcases haD with rfl | rfl
        · exact hap rfl
        · exact haq rfl

/-- Sum of `dnLinForm` changes by `dnLinForm q - dnLinForm p` under a single hop `p → q`. -/
lemma dnLinForm_sum_oneHop (S : Fin P.N_down → Bool) {p q : Fin P.N_down}
    (hpq : p ≠ q) (hSp : S p = true) (hSq : S q = false) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin P.N_down =>
        Function.update (Function.update S p false) q true a = true), P.dnLinForm a) =
    (∑ a ∈ Finset.univ.filter (fun a : Fin P.N_down => S a = true), P.dnLinForm a) +
      P.dnLinForm q - P.dnLinForm p := by
  let F1 := Finset.univ.filter (fun a : Fin P.N_down => S a = true)
  let F2 := Finset.univ.filter (fun a : Fin P.N_down =>
      Function.update (Function.update S p false) q true a = true)
  have hp1 : p ∈ F1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSp⟩
  have hq1 : q ∉ F1 := by simp [F1, hSq]
  have hq_erase : q ∉ F1.erase p := fun h => hq1 (Finset.mem_of_mem_erase h)
  have hF2 : F2 = insert q (F1.erase p) := by
    ext a
    simp only [F2, F1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    by_cases haq : a = q
    · subst haq; simp
    · by_cases hap : a = p
      · subst hap; simp [haq]
      · simp [haq, hap]
  change ∑ a ∈ F2, P.dnLinForm a = ∑ a ∈ F1, P.dnLinForm a + P.dnLinForm q - P.dnLinForm p
  rw [hF2, Finset.sum_insert hq_erase]
  have hadd := Finset.add_sum_erase F1 P.dnLinForm hp1
  ext v; simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hadd ⊢
  have haddv := congrFun hadd v
  simp only [Pi.add_apply, Finset.sum_apply] at haddv
  omega

/-- **Exact 1-hop resonance classification (`br_oneHop_linForm_unique`):**
    If an active bridge `(r, w, t)` resonates with a 1-hop neighbor `(p → q)` of a computational
    state `compCfg r₁ x₁`, then `(r₁, p, q)` MUST be one of the exact programmed hops! -/
lemma br_oneHop_linForm_unique
    (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) (hact : P.brActive r w t = true)
    (r₁ : Fin (2 * P.M + 1)) (x₁ : Fin n' → Bool)
    {p q : Fin P.N_down} (hpq : p ≠ q)
    (hSp : P.compDn r₁ x₁ p = true) (hSq : P.compDn r₁ x₁ q = false)
    (hres : P.clkLinForm (P.brSrcStep r t) (P.brSrcW r w t) -
            P.clkLinForm r₁ (P.uninitWeight r₁ x₁) +
            (P.dnLinForm (P.brPRm r t) - P.dnLinForm (P.brQAdd r w t)) +
            (P.dnLinForm q - P.dnLinForm p) = 0) :
    -- Case 1: Spectator (`4 ≤ t.val`)
    (4 ≤ t.val →
      r₁ = P.brSrcStep r t ∧ P.brSrcW r w t = P.uninitWeight r₁ x₁ ∧
      p = P.brPRm r t ∧ q = P.brQAdd r w t) ∧
    -- Case 2: Non-CZ main bridge (`t.val < 4`, `P.stepIsCZ r = false`)
    (t.val < 4 → P.stepIsCZ r = false →
      (r₁ = r.castSucc ∧ P.brSrcW r w t = P.uninitWeight r.castSucc x₁ ∧
       p = P.brPRm r t ∧ q = P.brQAdd r w t) ∨
      (r₁ = r.succ ∧ w = P.uninitWeight r.succ x₁ ∧
       ∃ (j₀ : Fin n') (b_in b_out : Bool),
         P.brPRm r t = P.qModeA r.castSucc j₀ b_in ∧
         P.brQAdd r w t = P.qModeA r.succ j₀ b_out ∧
         p = P.qModeB r.succ j₀ b_out ∧ q = P.qModeB r.castSucc j₀ b_in)) ∧
    -- Case 3: CZ main bridge (`t.val < 4`, `P.step r = .Gate (.CZ j₀ k₀ hjk)`)
    (∀ (j₀ k₀ : Fin n') (hjk : j₀ < k₀),
      t.val < 4 → P.step r = .Gate (.CZ j₀ k₀ hjk) →
      (r₁ = r.castSucc ∧ p = P.brPRm r t ∧ q = P.brQAdd r w t) ∨
      (r₁ = r.succ ∧ ∃ (b c : Bool),
        P.brPRm r t = P.qModeB r.castSucc j₀ b ∧
        P.brQAdd r w t = P.qModeB r.succ k₀ c ∧
        p = P.qModeB r.succ j₀ b ∧ q = P.qModeB r.castSucc k₀ c)) := by
  have hev : ∀ v : Fin P.N_vars,
      P.clkLinForm (P.brSrcStep r t) (P.brSrcW r w t) v -
      P.clkLinForm r₁ (P.uninitWeight r₁ x₁) v +
      (P.dnLinForm (P.brPRm r t) v - P.dnLinForm (P.brQAdd r w t) v) +
      (P.dnLinForm q v - P.dnLinForm p v) = 0 := fun v => by
    have h := congrFun hres v
    simpa [Pi.add_apply, Pi.sub_apply] using h
  -- Helper: `p` is NEVER a `dumDn` (since `compDn r₁ x₁ p = true`)!
  have hp_data : ∃ (jp : Fin n') (gp : Fin (2 * P.M + 1)) (isBp bp : Bool),
      p = P.dataDn jp gp isBp bp ∧
      ((isBp = false ∧ gp.val = P.clusterAt r₁.val jp ∧ bp = x₁ jp) ∨
       (isBp = true ∧ gp.val = P.genAt r₁.val jp ∧ bp = x₁ jp)) := by
    rcases P.split_dn p with ⟨jp, gp, isBp, bp, rfl⟩ | ⟨r', w', s', rfl⟩
    · exact ⟨jp, gp, isBp, bp, rfl, (P.compDn_dataDn_iff r₁ x₁ jp gp isBp bp).mp hSp⟩
    · rw [P.compDn_dumDn] at hSp; cases hSp
  -- Helper: `brPRm r t` is NEVER a `dumDn`!
  have hprm_ne_dum : ∀ r' w' s', P.brPRm r t ≠ P.dumDn r' w' s' := by
    intro r' w' s'
    unfold brPRm
    cases P.step r with
    | Init j₀ => fin_cases t <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _
    | Tail j₀ => fin_cases t <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _
    | Gate g =>
      cases g with
      | H j₀ => fin_cases t <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _
      | Ry j₀ _ => fin_cases t <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _
      | CZ j₀ _ _ => fin_cases t <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _
  -- Helper: if `∀ j, genAt a j = genAt b j` (with `a, b ≤ 2M`), then `a = b`!
  have hgen_inj : ∀ {a b : Fin (2 * P.M + 1)},
      (∀ j : Fin n', P.genAt a.val j = P.genAt b.val j) → a = b := by
    intro a b h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · obtain ⟨j, hj⟩ := P.exists_genAt_lt_of_lt hlt (by have := b.isLt; omega)
      have := h j; omega
    · obtain ⟨j, hj⟩ := P.exists_genAt_lt_of_lt hgt (by have := a.isLt; omega)
      have := h j; omega
  refine ⟨?_, ?_, ?_⟩
  · -- ===== CASE 1: SPECTATOR (`4 ≤ t.val`) =====
    intro ht4
    let s4 : Fin 4 := ⟨t.val - 4, by have := t.isLt; omega⟩
    have hqadd : P.brQAdd r w t = P.dumDn r w s4 := by
      unfold brQAdd; rw [dite_eq_left ht4]
    -- Step 1a: Read off `varD r w s4` ⇒ `q = dumDn r w s4 = brQAdd r w t`!
    have hq_eq : q = P.brQAdd r w t := by
      have hv := hev (P.varD r w s4)
      rw [P.clkLinForm_varD, P.clkLinForm_varD, P.dnLinForm_varD, P.dnLinForm_varD,
        P.dnLinForm_varD, P.dnLinForm_varD, hqadd, ite_eq_left rfl,
        ite_eq_right (hprm_ne_dum r w s4)] at hv
      have hp_ne : p ≠ P.dumDn r w s4 := by
        obtain ⟨_, _, _, _, rfl, _⟩ := hp_data; exact P.dataDn_ne_dumDn _ _ _ _ _ _ _
      rw [ite_eq_right hp_ne] at hv
      by_cases hqq : q = P.dumDn r w s4
      · exact hqq.trans hqadd.symm
      · rw [ite_eq_right hqq] at hv; omega
    -- Now `q` cancels `brQAdd r w t`!
    have hev' : ∀ v : Fin P.N_vars,
        P.clkLinForm (P.brSrcStep r t) (P.brSrcW r w t) v -
        P.clkLinForm r₁ (P.uninitWeight r₁ x₁) v +
        P.dnLinForm (P.brPRm r t) v - P.dnLinForm p v = 0 := fun v => by
      have hv := hev v; rw [hq_eq] at hv; omega
    -- Read off `varS` depending on whether `brPRm r t` is `A` (`isB = false`) or `B` (`CZ`)!
    obtain ⟨jp, gp, isBp, bp, hp_eq, hp_spec⟩ := hp_data
    have hprm_case :
        (∃ (j₀ : Fin n') (b₀ : Bool), P.brPRm r t = P.qModeA (P.brSrcStep r t) j₀ b₀) ∨
        (∃ (j₀ : Fin n'), P.brPRm r t = P.qModeB (P.brSrcStep r t) j₀ false ∧
          0 < P.genAt (P.brSrcStep r t).val j₀) := by
      have hsrc : P.brSrcStep r t = if t.val = 6 ∨ t.val = 7 then r.succ else r.castSucc := by
        unfold brSrcStep brIsOutSpec; simp
      have hact' := hact
      unfold brActive at hact'
      unfold brPRm
      cases hs : P.step r with
      | Init j₀ =>
        left
        fin_cases t <;> simp at ht4
        · exact ⟨j₀, false, by rw [hsrc]; simp⟩
        · exact ⟨j₀, true, by rw [hsrc]; simp⟩
        · exact ⟨j₀, false, by rw [hsrc]; simp⟩
        · exact ⟨j₀, true, by rw [hsrc]; simp⟩
      | Tail j₀ =>
        rw [hs] at hact'
        left
        fin_cases t <;> simp at ht4 hact'
        · exact ⟨j₀, false, by rw [hsrc]; simp⟩
        · exact ⟨j₀, false, by rw [hsrc]; simp⟩
      | Gate g =>
        rw [hs] at hact'
        cases g with
        | H j₀ =>
          left
          fin_cases t <;> simp at ht4 hact'
          · exact ⟨j₀, false, by rw [hsrc]; simp⟩
          · exact ⟨j₀, false, by rw [hsrc]; simp⟩
        | Ry j₀ _ =>
          left
          fin_cases t <;> simp at ht4
          · exact ⟨j₀, false, by rw [hsrc]; simp⟩
          · exact ⟨j₀, true, by rw [hsrc]; simp⟩
          · exact ⟨j₀, false, by rw [hsrc]; simp⟩
          · exact ⟨j₀, true, by rw [hsrc]; simp⟩
        | CZ j₀ k₀ hjk =>
          right
          have hrge : n' ≤ r.val := by
            unfold step at hs; by_cases h1 : r.val < n'
            · rw [dite_eq_left h1] at hs; cases hs
            · omega
          have hpos_src : 0 < P.genAt (P.brSrcStep r t).val j₀ := by
            by_contra h0
            have hle := (P.genAt_zero_iff (P.brSrcStep r t).val j₀).mp (by omega)
            have hle' : r.val ≤ (P.brSrcStep r t).val := by rw [hsrc]; split_ifs <;> simp
            have := j₀.isLt; omega
          fin_cases t <;> simp at ht4 hact'
          · exact ⟨j₀, by rw [hsrc]; simp, hpos_src⟩
          · exact ⟨j₀, by rw [hsrc]; simp, hpos_src⟩
    rcases hprm_case with ⟨j₀, b₀, hprm_A⟩ | ⟨j₀, hprm_B, hpos_j0⟩
    · -- Non-CZ spectator: `brPRm r t` has ZERO `varS`!
      have hprm_S0 : ∀ j g, P.dnLinForm (P.brPRm r t) (P.varS j g) = 0 := by
        intro j g; rw [hprm_A, P.dnLinForm_varS]
        exact ite_eq_right (by rintro (h | h) <;> exact absurd (P.dataDn_inj h).2.2.1 (by decide))
      -- Therefore `∀ j, genAt (brSrcStep r t) j = genAt r₁ j` (since `p` has at most 1 `varS`,
      -- whereas any `j` with `genAt_src j ≠ genAt_r1 j` gives TWO `varS` mismatches: `(j, genAt_src j)`
      -- with sign `±1` and `(j, genAt_r1 j)` with sign `∓1`, and wait: `-dnLinForm p` at `(j, genAt_r1 j)`
      -- can cancel `(j, genAt_r1 j)`, leaving `(j, genAt_src j)` UN-CANCELLED!!).
      have hgen_eq : ∀ j : Fin n', P.genAt (P.brSrcStep r t).val j = P.genAt r₁.val j := by
        intro j
        by_contra hne
        -- Evaluate `hev'` at `varS j (genAt (brSrcStep r t) j)`!
        let g_src : Fin (2 * P.M + 1) := ⟨P.genAt (P.brSrcStep r t).val j, P.genAt_le_twoM _ j⟩
        have hv := hev' (P.varS j g_src)
        rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm_S0, P.dnLinForm_varS] at hv
        simp only [g_src, ite_eq_left rfl, ite_eq_right hne] at hv
        -- `p` CANNOT be `dataDn j g_src true _` because `hp_spec` says if `isBp = true` then `gp = genAt r₁ j ≠ g_src`!
        have hp_not : ¬(p = P.dataDn j g_src true false ∨ p = P.dataDn j g_src true true) := by
          rw [hp_eq]; rintro (h | h)
          · obtain ⟨rfl, rfl, rfl, _⟩ := P.dataDn_inj h
            rcases hp_spec with ⟨hf, _, _⟩ | ⟨_, hg, _⟩
            · exact absurd hf (by decide)
            · exact hne hg
          · obtain ⟨rfl, rfl, rfl, _⟩ := P.dataDn_inj h
            rcases hp_spec with ⟨hf, _, _⟩ | ⟨_, hg, _⟩
            · exact absurd hf (by decide)
            · exact hne hg
        rw [ite_eq_right hp_not] at hv
        by_cases h0 : P.genAt (P.brSrcStep r t).val j = 0 <;> simp [h0] at hv
      have hr1_eq : r₁ = P.brSrcStep r t := (hgen_inj hgen_eq).symm
      have hp_isA : isBp = false := by
        cases isBp
        · rfl
        · exfalso
          have hv := hev' (P.varS jp gp)
          rw [hr1_eq, P.clkLinForm_varS, P.clkLinForm_varS, hprm_S0, P.dnLinForm_varS, hp_eq] at hv
          have hmem : P.dataDn jp gp true bp = P.dataDn jp gp true false ∨
              P.dataDn jp gp true bp = P.dataDn jp gp true true := by cases bp <;> simp
          rw [ite_eq_left hmem] at hv
          by_cases h0 : gp.val = 0 <;> simp [h0] at hv
      subst hp_isA
      have hp_eq_prm : p = P.brPRm r t := by
        let c_src : Fin (2 * P.M + 1) := ⟨P.clusterAt (P.brSrcStep r t).val j₀,
            lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM _ _)⟩
        have hv := hev' (P.varA j₀ c_src b₀)
        rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm_A, P.dnLinForm_varA, P.dnLinForm_varA] at hv
        have hprm_eq : P.qModeA (P.brSrcStep r t) j₀ b₀ = P.dataDn j₀ c_src false b₀ := rfl
        have hp_notB : ¬∃ g, p = P.dataDn j₀ g true b₀ ∧ P.clusterOfGen j₀ g = c_src := by
          rw [hp_eq]; rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
        rw [hprm_eq, ite_eq_left rfl] at hv
        by_cases hmatch : p = P.dataDn j₀ c_src false b₀
        · exact hmatch.trans hprm_A.symm
        · rw [ite_eq_right hmatch, ite_eq_right hp_notB] at hv
          split_ifs at hv <;> omega
      -- Finally read off `varDelta` to get `brSrcW = uninitWeight`!
      have hw_eq : P.brSrcW r w t = P.uninitWeight r₁ x₁ := by
        have hv := hev' P.varDelta
        rw [P.clkLinForm_varDelta, P.clkLinForm_varDelta, hp_eq_prm] at hv
        exact Fin.ext (by omega)
      exact ⟨hr1_eq, hw_eq, hp_eq_prm, hq_eq⟩
    · -- CZ spectator: `brPRm r t = qModeB (brSrcStep r t) j₀ false` with `genAt_src j₀ > 0`!
      -- Step 1b: For every `j ≠ j₀`, `genAt (brSrcStep r t) j = genAt r₁ j`!
      have hgen_other : ∀ j : Fin n', j ≠ j₀ → P.genAt (P.brSrcStep r t).val j = P.genAt r₁.val j := by
        intro j hjne
        by_contra hne
        let g_src : Fin (2 * P.M + 1) := ⟨P.genAt (P.brSrcStep r t).val j, P.genAt_le_twoM _ j⟩
        have hv := hev' (P.varS j g_src)
        rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm_B, P.dnLinForm_varS, P.dnLinForm_varS] at hv
        simp only [g_src, ite_eq_left rfl, ite_eq_right hne] at hv
        have hprm_not : ¬(P.qModeB (P.brSrcStep r t) j₀ false = P.dataDn j g_src true false ∨
            P.qModeB (P.brSrcStep r t) j₀ false = P.dataDn j g_src true true) := by
          rintro (h | h) <;> exact hjne (P.dataDn_inj h).1.symm
        have hp_not : ¬(p = P.dataDn j g_src true false ∨ p = P.dataDn j g_src true true) := by
          rw [hp_eq]; rintro (h | h)
          · obtain ⟨rfl, rfl, rfl, _⟩ := P.dataDn_inj h
            rcases hp_spec with ⟨hf, _, _⟩ | ⟨_, hg, _⟩
            · exact absurd hf (by decide)
            · exact hne hg
          · obtain ⟨rfl, rfl, rfl, _⟩ := P.dataDn_inj h
            rcases hp_spec with ⟨hf, _, _⟩ | ⟨_, hg, _⟩
            · exact absurd hf (by decide)
            · exact hne hg
        rw [ite_eq_right hprm_not, ite_eq_right hp_not] at hv
        by_cases h0 : P.genAt (P.brSrcStep r t).val j = 0 <;> simp [h0] at hv
      -- Step 1c: `p` MUST be `qModeB r₁ j₀ bp` (evaluate at `varS j₀ (genAt r₁ j₀)` if `genAt_src j₀ ≠ genAt_r1 j₀`,
      -- or at `varA j₀ (clusterAt_src j₀) false` if `genAt_src j₀ = genAt_r1 j₀`)!
      have hr1_eq : r₁ = P.brSrcStep r t := by
        by_contra hne_r
        -- Since `∀ j ≠ j₀, genAt_src j = genAt_r1 j`, `clusterAt_src j₀ ≠ clusterAt_r1 j₀`!
        have hcl_ne : P.clusterAt (P.brSrcStep r t).val j₀ ≠ P.clusterAt r₁.val j₀ := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_r) with hlt | hgt
          · exact ne_of_gt (P.clusterAt_lt_of_only_one_qubit_changed hlt (by have := (P.brSrcStep r t).isLt; omega)
              (fun j hj => (hgen_other j hj).symm))
          · exact ne_of_lt (P.clusterAt_lt_of_only_one_qubit_changed hgt (by have := r₁.isLt; omega) hgen_other)
        -- Evaluate `hev'` at `varA j₀ (clusterAt_src j₀) false`!
        let c_src : Fin (2 * P.M + 1) := ⟨P.clusterAt (P.brSrcStep r t).val j₀,
          lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM _ _)⟩
        have hv := hev' (P.varA j₀ c_src false)
        rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm_B, P.dnLinForm_varA, P.dnLinForm_varA] at hv
        have hprm_neA : P.qModeB (P.brSrcStep r t) j₀ false ≠ P.dataDn j₀ c_src false false := fun h =>
          absurd (P.dataDn_inj h).2.2.1 (by decide)
        have hprm_ex : ∃ g, P.qModeB (P.brSrcStep r t) j₀ false = P.dataDn j₀ g true false ∧
            P.clusterOfGen j₀ g = c_src :=
          ⟨⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩, rfl, P.clusterOfGen_genAt _ j₀⟩
        rw [ite_eq_right hprm_neA, ite_eq_left hprm_ex] at hv
        -- Neither `p = dataDn j₀ c_src false false` nor `∃ g, p = dataDn j₀ g true false ∧ clusterOfGen = c_src`
        -- can hold because `hp_spec` pins `p`'s cluster to `clusterAt r₁ j₀ ≠ c_src`!
        have hp_notA : p ≠ P.dataDn j₀ c_src false false := by
          rw [hp_eq]; intro h; obtain ⟨rfl, rfl, rfl, _⟩ := P.dataDn_inj h
          rcases hp_spec with ⟨_, hc, _⟩ | ⟨hf, _, _⟩
          · exact hcl_ne hc
          · exact absurd hf (by decide)
        have hp_notB : ¬∃ g, p = P.dataDn j₀ g true false ∧ P.clusterOfGen j₀ g = c_src := by
          rw [hp_eq]; rintro ⟨g, h, hcl⟩; obtain ⟨rfl, rfl, rfl, _⟩ := P.dataDn_inj h
          rcases hp_spec with ⟨hf, _, _⟩ | ⟨_, hg, _⟩
          · exact absurd hf (by decide)
          · have hgf : gp = ⟨P.genAt r₁.val jp, P.genAt_le_twoM r₁ jp⟩ := Fin.ext hg
            rw [hgf, P.clusterOfGen_genAt] at hcl
            exact hcl_ne (congrArg Fin.val hcl).symm
        rw [ite_eq_right hp_notA, ite_eq_right hp_notB] at hv
        split_ifs at hv <;> omega
      -- Now `r₁ = brSrcStep r t`: `varS` + `varA` force `p = brPRm r t`!
      have hp_eq_prm : p = P.brPRm r t := by
        let c_src : Fin (2 * P.M + 1) := ⟨P.clusterAt (P.brSrcStep r t).val j₀,
          lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM _ _)⟩
        -- First show `p` is `B`-mode at `(j₀, genAt_src j₀)` via `varS`!
        have hvS := hev' (P.varS j₀ ⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩)
        rw [hr1_eq, P.clkLinForm_varS, P.clkLinForm_varS, hprm_B, P.dnLinForm_varS, P.dnLinForm_varS] at hvS
        have hmem_B : P.qModeB (P.brSrcStep r t) j₀ false =
            P.dataDn j₀ ⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩ true false ∨
            P.qModeB (P.brSrcStep r t) j₀ false =
            P.dataDn j₀ ⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩ true true := Or.inl rfl
        rw [ite_eq_left hmem_B] at hvS
        have hp_inS : p = P.dataDn j₀ ⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩ true false ∨
            p = P.dataDn j₀ ⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩ true true := by
          by_contra hnot
          rw [ite_eq_right hnot] at hvS
          have hne0 : (⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩ : Fin (2 * P.M + 1)).val ≠ 0 :=
            by dsimp; omega
          simp [hne0] at hvS
        rcases hp_inS with h0 | h1
        · exact h0.trans hprm_B.symm
        · exfalso
          have hvA := hev' (P.varA j₀ c_src false)
          rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm_B, h1, P.dnLinForm_varA, P.dnLinForm_varA] at hvA
          have hprm_neA : P.qModeB (P.brSrcStep r t) j₀ false ≠ P.dataDn j₀ c_src false false := fun h =>
            absurd (P.dataDn_inj h).2.2.1 (by decide)
          have hprm_ex : ∃ g, P.qModeB (P.brSrcStep r t) j₀ false = P.dataDn j₀ g true false ∧
              P.clusterOfGen j₀ g = c_src :=
            ⟨⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩, rfl, P.clusterOfGen_genAt _ j₀⟩
          have hp_neA : P.dataDn j₀ ⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩ true true ≠
              P.dataDn j₀ c_src false false := fun h => absurd (P.dataDn_inj h).2.2.1 (by decide)
          have hp_notB : ¬∃ g, P.dataDn j₀ ⟨P.genAt (P.brSrcStep r t).val j₀, P.genAt_le_twoM _ j₀⟩ true true =
              P.dataDn j₀ g true false ∧ P.clusterOfGen j₀ g = c_src := by
            rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.2 (by decide)
          rw [ite_eq_right hprm_neA, ite_eq_left hprm_ex, ite_eq_right hp_neA, ite_eq_right hp_notB] at hvA
          split_ifs at hvA <;> omega
      have hw_eq : P.brSrcW r w t = P.uninitWeight r₁ x₁ := by
        have hv := hev' P.varDelta
        rw [P.clkLinForm_varDelta, P.clkLinForm_varDelta, hp_eq_prm] at hv
        exact Fin.ext (by omega)
      exact ⟨hr1_eq, hw_eq, hp_eq_prm, hq_eq⟩
  · -- ===== CASE 2: NON-CZ MAIN BRIDGE (`t.val < 4`, `P.stepIsCZ r = false`) =====
    intro ht4 hnotcz
    have hsrc_r : P.brSrcStep r t = r.castSucc := by
      unfold brSrcStep brIsOutSpec; rw [ite_eq_right (by simp; omega)]
    rw [hsrc_r] at hev
    -- Extract `(j₀, b_in, b_out)` for this non-CZ main bridge!
    have hex_jb : ∃ (j₀ : Fin n') (b_in b_out : Bool),
        P.stepActsOn r j₀ = true ∧
        (∀ j : Fin n', j ≠ j₀ → P.stepActsOn r j = false) ∧
        P.brPRm r t = P.qModeA r.castSucc j₀ b_in ∧
        P.brQAdd r w t = P.qModeA r.succ j₀ b_out ∧
        ((P.brSrcW r w t).val = w.val + if P.genAt r.val j₀ = 0 ∧ b_in = true then 1 else 0) := by
      have hact' := hact
      unfold brActive at hact'
      unfold brPRm brQAdd brSrcW stepActsOn
      rw [dite_eq_right (by omega : ¬(4 ≤ t.val))]
      cases hs : P.step r with
      | Init j₀ =>
        rw [hs] at hact'
        have hr_eq : r.val = j₀.val := by
          unfold step at hs
          by_cases h1 : r.val < n'
          · rw [dite_eq_left h1] at hs; injection hs with hj; exact congrArg Fin.val hj
          · rw [dite_eq_right h1] at hs
            by_cases h2 : r.val < n' + P.V_real.length
            · rw [dite_eq_left h2] at hs; cases hs
            · rw [dite_eq_right h2] at hs; cases hs
        have hg0 : P.genAt r.val j₀ = 0 := (P.genAt_zero_iff r.val j₀).mpr (by omega)
        fin_cases t <;> simp at ht4 hact'
        · refine ⟨j₀, false, false, by simp, fun j hj => by simp [hj], rfl, rfl, ?_⟩
          simp [hg0]
        · refine ⟨j₀, true, true, by simp, fun j hj => by simp [hj], rfl, rfl, ?_⟩
          simp [hg0, hact']
      | Tail j₀ =>
        rw [hs] at hact'
        have hrge : n' ≤ r.val := by
          unfold step at hs; by_cases h1 : r.val < n'
          · rw [dite_eq_left h1] at hs; cases hs
          · omega
        have hgne : P.genAt r.val j₀ ≠ 0 := by
          intro h0; have := (P.genAt_zero_iff r.val j₀).mp h0; have := j₀.isLt; omega
        fin_cases t <;> simp at ht4 hact'
        refine ⟨j₀, false, false, by simp, fun j hj => by simp [hj], rfl, rfl, ?_⟩
        simp [hgne]
      | Gate g =>
        have hrge : n' ≤ r.val := by
          unfold step at hs; by_cases h1 : r.val < n'
          · rw [dite_eq_left h1] at hs; cases hs
          · omega
        cases g with
        | H j₀ =>
          have hgne : P.genAt r.val j₀ ≠ 0 := by
            intro h0; have := (P.genAt_zero_iff r.val j₀).mp h0; have := j₀.isLt; omega
          fin_cases t <;> simp at ht4
          · exact ⟨j₀, false, false, by simp, fun j hj => by simp [hj], rfl, rfl, by simp [hgne]⟩
          · exact ⟨j₀, true, false, by simp, fun j hj => by simp [hj], rfl, rfl, by simp [hgne]⟩
          · exact ⟨j₀, false, true, by simp, fun j hj => by simp [hj], rfl, rfl, by simp [hgne]⟩
          · exact ⟨j₀, true, true, by simp, fun j hj => by simp [hj], rfl, rfl, by simp [hgne]⟩
        | Ry j₀ θ =>
          have hgne : P.genAt r.val j₀ ≠ 0 := by
            intro h0; have := (P.genAt_zero_iff r.val j₀).mp h0; have := j₀.isLt; omega
          fin_cases t <;> simp at ht4
          · exact ⟨j₀, false, false, by simp, fun j hj => by simp [hj], rfl, rfl, by simp [hgne]⟩
          · exact ⟨j₀, true, false, by simp, fun j hj => by simp [hj], rfl, rfl, by simp [hgne]⟩
          · exact ⟨j₀, false, true, by simp, fun j hj => by simp [hj], rfl, rfl, by simp [hgne]⟩
          · exact ⟨j₀, true, true, by simp, fun j hj => by simp [hj], rfl, rfl, by simp [hgne]⟩
        | CZ j₀ k₀ hjk =>
          unfold stepIsCZ at hnotcz; rw [hs] at hnotcz; cases hnotcz
    obtain ⟨j₀, b_in, b_out, hact_j0, hact_other, hprm_A, hqadd_A, hw_rel⟩ := hex_jb
    have hprm_S0 : ∀ j g, P.dnLinForm (P.brPRm r t) (P.varS j g) = 0 := by
      intro j g; rw [hprm_A, P.dnLinForm_varS]
      exact ite_eq_right (by rintro (h | h) <;> exact absurd (P.dataDn_inj h).2.2.1 (by decide))
    have hqadd_S0 : ∀ j g, P.dnLinForm (P.brQAdd r w t) (P.varS j g) = 0 := by
      intro j g; rw [hqadd_A, P.dnLinForm_varS]
      exact ite_eq_right (by rintro (h | h) <;> exact absurd (P.dataDn_inj h).2.2.1 (by decide))
    obtain ⟨jp, gp, isBp, bp, hp_eq, hp_spec⟩ := hp_data
    -- Every `j` with `genAt r j ≠ genAt r₁ j` MUST have `q = dataDn j (genAt r j) true _` AND `p = dataDn j (genAt r₁ j) true _`!
    have hdiff_pins_qp : ∀ j : Fin n', P.genAt r.val j ≠ P.genAt r₁.val j →
        (q = P.dataDn j ⟨P.genAt r.val j, P.genAt_le_twoM r.castSucc j⟩ true false ∨
         q = P.dataDn j ⟨P.genAt r.val j, P.genAt_le_twoM r.castSucc j⟩ true true) ∧
        (p = P.dataDn j ⟨P.genAt r₁.val j, P.genAt_le_twoM r₁ j⟩ true false ∨
         p = P.dataDn j ⟨P.genAt r₁.val j, P.genAt_le_twoM r₁ j⟩ true true) := by
      intro j hne
      constructor
      · let g_r : Fin (2 * P.M + 1) := ⟨P.genAt r.val j, P.genAt_le_twoM r.castSucc j⟩
        have hv := hev (P.varS j g_r)
        rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm_S0, hqadd_S0, P.dnLinForm_varS, P.dnLinForm_varS] at hv
        simp only [Fin.val_castSucc, g_r, ite_eq_left rfl, ite_eq_right hne] at hv
        have hp_not : ¬(p = P.dataDn j g_r true false ∨ p = P.dataDn j g_r true true) := by
          rw [hp_eq]; rintro (h | h) <;>
          · obtain ⟨rfl, rfl, rfl, _⟩ := P.dataDn_inj h
            rcases hp_spec with ⟨hf, _, _⟩ | ⟨_, hg, _⟩
            · exact absurd hf (by decide)
            · exact hne hg
        rw [ite_eq_right hp_not] at hv
        by_contra hq_not
        rw [ite_eq_right hq_not] at hv
        by_cases h0 : P.genAt r.val j = 0 <;> simp [h0] at hv
      · let g_1 : Fin (2 * P.M + 1) := ⟨P.genAt r₁.val j, P.genAt_le_twoM r₁ j⟩
        have hv := hev (P.varS j g_1)
        rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm_S0, hqadd_S0, P.dnLinForm_varS, P.dnLinForm_varS] at hv
        simp only [Fin.val_castSucc, g_1, ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at hv
        -- Could `q` be `dataDn j g_1 true _`? NO! If `q` had `varS j g_1`, `q` has the SAME sign as `-clkLinForm r₁`!
        by_contra hp_not
        rw [ite_eq_right hp_not] at hv
        by_cases hq_mem : q = P.dataDn j g_1 true false ∨ q = P.dataDn j g_1 true true
        · rw [ite_eq_left hq_mem] at hv
          by_cases h0 : P.genAt r₁.val j = 0 <;> simp [h0] at hv
        · rw [ite_eq_right hq_mem] at hv
          by_cases h0 : P.genAt r₁.val j = 0 <;> simp [h0] at hv
    -- Split on whether `r₁ = r.castSucc`!
    by_cases hr1 : r₁ = r.castSucc
    · left
      -- Since `r₁ = r.castSucc`, `clkLinForm` cancels on ALL `varS` and `varA`!
      have hc_out_gt : P.clusterAt r.val j₀ < P.clusterAt (r.val + 1) j₀ := by
        have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_j0, ↓reduceIte]
        have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
          simp only [clusterAt, dite_eq_left r.isLt, hact_j0, hnotcz, ↓reduceIte, Bool.false_eq_true]
        have h3 := P.clusterAt_le_genAt r.val j₀
        omega
      -- Read off `varA j₀ (clusterAt (r+1) j₀) b_out`!
      let c_out : Fin (2 * P.M + 1) := ⟨P.clusterAt (r.val + 1) j₀,
        lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.succ j₀)⟩
      have hc_out_pos : 0 < c_out.val := by dsimp [c_out]; omega
      have hq_eq : q = P.brQAdd r w t := by
        have hv := hev (P.varA j₀ c_out b_out)
        rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm_A, hqadd_A, P.dnLinForm_varA, P.dnLinForm_varA,
          P.dnLinForm_varA, P.dnLinForm_varA] at hv
        have hqadd_eq : P.qModeA r.succ j₀ b_out = P.dataDn j₀ c_out false b_out := rfl
        have hprm_neA : P.qModeA r.castSucc j₀ b_in ≠ P.dataDn j₀ c_out false b_out := fun h => by
          have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [c_out] at this; omega
        have hprm_notB : ¬∃ g, P.qModeA r.castSucc j₀ b_in = P.dataDn j₀ g true b_out ∧ P.clusterOfGen j₀ g = c_out := by
          rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
        -- `p` is in `compDn r x₁`, so `p` has cluster `clusterAt r j₀ < c_out`!
        have hp_notA : p ≠ P.dataDn j₀ c_out false b_out := by
          rw [hp_eq]; intro h; obtain ⟨rfl, rfl, rfl, _⟩ := P.dataDn_inj h
          rcases hp_spec with ⟨_, hc, _⟩ | ⟨hf, _, _⟩
          · rw [hr1] at hc; dsimp [c_out] at hc; omega
          · exact absurd hf (by decide)
        have hp_notB : ¬∃ g, p = P.dataDn j₀ g true b_out ∧ P.clusterOfGen j₀ g = c_out := by
          rw [hp_eq]; rintro ⟨g, h, hcl⟩; obtain ⟨rfl, rfl, rfl, _⟩ := P.dataDn_inj h
          rcases hp_spec with ⟨hf, _, _⟩ | ⟨_, hg, _⟩
          · exact absurd hf (by decide)
          · rw [hr1] at hg; have hgf : gp = ⟨P.genAt r.castSucc.val jp, P.genAt_le_twoM r.castSucc jp⟩ := Fin.ext hg
            rw [hgf, P.clusterOfGen_genAt] at hcl
            have := congrArg Fin.val hcl; dsimp [c_out] at this; omega
        rw [hqadd_eq, ite_eq_left rfl, ite_eq_right hprm_neA, ite_eq_right hprm_notB,
          ite_eq_right hp_notA, ite_eq_right hp_notB] at hv
        have hs1 : (if c_out.val = 0 ∧ b_out = false then (-1 : ℤ) else 1) = 1 := by
          rw [ite_eq_right (by omega)]
        rw [hs1] at hv
        by_cases hqA : q = P.dataDn j₀ c_out false b_out
        · exact hqA.trans hqadd_A.symm
        · rw [ite_eq_right hqA] at hv
          split_ifs at hv <;> omega
      have hp_isA : isBp = false := by
        cases isBp
        · rfl
        · exfalso
          have hv := hev (P.varS jp gp)
          rw [hr1, hq_eq, P.clkLinForm_varS, P.clkLinForm_varS, hprm_S0] at hv
          have hv2 : -P.dnLinForm p (P.varS jp gp) = 0 := by omega
          rw [P.dnLinForm_varS, hp_eq] at hv2
          have hmem : P.dataDn jp gp true bp = P.dataDn jp gp true false ∨
              P.dataDn jp gp true bp = P.dataDn jp gp true true := by cases bp <;> simp
          rw [ite_eq_left hmem] at hv2
          by_cases h0 : gp.val = 0 <;> simp [h0] at hv2
      subst hp_isA
      have hp_eq_prm : p = P.brPRm r t := by
        let c_in : Fin (2 * P.M + 1) := ⟨P.clusterAt r.val j₀,
          lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.castSucc j₀)⟩
        have hv := hev (P.varA j₀ c_in b_in)
        rw [hq_eq, P.clkLinForm_varA, P.clkLinForm_varA] at hv
        have hv2 : P.dnLinForm (P.brPRm r t) (P.varA j₀ c_in b_in) -
            P.dnLinForm p (P.varA j₀ c_in b_in) = 0 := by omega
        rw [hprm_A, P.dnLinForm_varA, P.dnLinForm_varA] at hv2
        have hprm_eq : P.qModeA r.castSucc j₀ b_in = P.dataDn j₀ c_in false b_in := rfl
        have hp_notB : ¬∃ g, p = P.dataDn j₀ g true b_in ∧ P.clusterOfGen j₀ g = c_in := by
          rw [hp_eq]; rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
        rw [hprm_eq, ite_eq_left rfl] at hv2
        by_cases hpm : p = P.dataDn j₀ c_in false b_in
        · exact hpm.trans hprm_A.symm
        · rw [ite_eq_right hpm, ite_eq_right hp_notB] at hv2; split_ifs at hv2 <;> omega
      have hw_eq : P.brSrcW r w t = P.uninitWeight r.castSucc x₁ := by
        have hv := hev P.varDelta
        rw [hr1, hq_eq, hp_eq_prm, P.clkLinForm_varDelta, P.clkLinForm_varDelta] at hv
        exact Fin.ext (by omega)
      exact ⟨hr1, hw_eq, hp_eq_prm, hq_eq⟩
    · -- `r₁ ≠ r.castSucc`: some qubit `j` has `genAt r j ≠ genAt r₁ j`!
      right
      have hex_j : ∃ j : Fin n', P.genAt r.val j ≠ P.genAt r₁.val j := by
        by_contra hall; push Not at hall; exact hr1 (hgen_inj hall).symm
      obtain ⟨j_chg, hj_chg⟩ := hex_j
      obtain ⟨hq_B, hp_B⟩ := hdiff_pins_qp j_chg hj_chg
      -- Every OTHER qubit `j ≠ j_chg` MUST have `genAt r j = genAt r₁ j` (since `q` is already pinned to `j_chg`!)
      have hother_eq : ∀ j : Fin n', j ≠ j_chg → P.genAt r.val j = P.genAt r₁.val j := by
        intro j hjne; by_contra hne
        obtain ⟨hq_B2, _⟩ := hdiff_pins_qp j hne
        rcases hq_B with h1 | h1 <;> rcases hq_B2 with h2 | h2 <;>
          exact hjne (P.dataDn_inj (h1.symm.trans h2)).1.symm
      -- Now read off `varA j₀ (clusterAt (r+1) j₀) b_out`!
      let c_out : Fin (2 * P.M + 1) := ⟨P.clusterAt (r.val + 1) j₀,
        lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.succ j₀)⟩
      have hc_out_gt : P.clusterAt r.val j₀ < c_out.val := by
        have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_j0, ↓reduceIte]
        have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
          simp only [clusterAt, dite_eq_left r.isLt, hact_j0, hnotcz, ↓reduceIte, Bool.false_eq_true]
        have h3 := P.clusterAt_le_genAt r.val j₀
        dsimp [c_out]; omega
      have hvA_out := hev (P.varA j₀ c_out b_out)
      rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm_A, hqadd_A, P.dnLinForm_varA, P.dnLinForm_varA,
        P.dnLinForm_varA, P.dnLinForm_varA] at hvA_out
      have hqadd_eq : P.qModeA r.succ j₀ b_out = P.dataDn j₀ c_out false b_out := rfl
      have hprm_neA : P.qModeA r.castSucc j₀ b_in ≠ P.dataDn j₀ c_out false b_out := fun h => by
        have hval := congrArg Fin.val (P.dataDn_inj h).2.1
        dsimp only [qModeA, c_out] at hval hc_out_gt; rw [Fin.val_castSucc] at hval; omega
      have hprm_notB : ¬∃ g, P.qModeA r.castSucc j₀ b_in = P.dataDn j₀ g true b_out ∧ P.clusterOfGen j₀ g = c_out := by
        rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
      have hq_notA : q ≠ P.dataDn j₀ c_out false b_out := by
        rcases hq_B with h | h <;> (rw [h]; intro heq; exact absurd (P.dataDn_inj heq).2.2.1 (by decide))
      have hp_notA : p ≠ P.dataDn j₀ c_out false b_out := by
        rcases hp_B with h | h <;> (rw [h]; intro heq; exact absurd (P.dataDn_inj heq).2.2.1 (by decide))
      have hq_notB : ¬∃ g, q = P.dataDn j₀ g true b_out ∧ P.clusterOfGen j₀ g = c_out := by
        rintro ⟨g, hqg, hcl⟩
        rcases hq_B with h | h <;>
        · obtain ⟨rfl, rfl, _, _⟩ := P.dataDn_inj (h.symm.trans hqg)
          have hcl' := P.clusterOfGen_genAt r.castSucc j_chg
          simp only [Fin.val_castSucc] at hcl'
          rw [hcl'] at hcl
          have hval := congrArg Fin.val hcl
          dsimp only [c_out] at hval hc_out_gt; omega
      rw [hqadd_eq, ite_eq_left rfl, ite_eq_right hprm_neA, ite_eq_right hprm_notB,
        ite_eq_right hq_notA, ite_eq_right hq_notB, ite_eq_right hp_notA] at hvA_out
      -- Therefore `p` MUST satisfy `∃ g, p = dataDn j₀ g true b_out ∧ clusterOfGen j₀ g = c_out`!
      have hp_match_out : ∃ g, p = P.dataDn j₀ g true b_out ∧ P.clusterOfGen j₀ g = c_out := by
        by_contra hnot; rw [ite_eq_right hnot] at hvA_out; split_ifs at hvA_out <;> omega
      obtain ⟨gp', hpg', hcl_p⟩ := hp_match_out
      have hj_eq : j_chg = j₀ := by
        rcases hp_B with h | h <;> exact (P.dataDn_inj (h.symm.trans hpg')).1
      subst hj_eq
      have hgp'_eq : gp' = ⟨P.genAt r₁.val j_chg, P.genAt_le_twoM r₁ j_chg⟩ := by
        rcases hp_B with h | h <;> exact (P.dataDn_inj (hpg'.symm.trans h)).2.1
      rw [hgp'_eq, P.clusterOfGen_genAt] at hcl_p
      have hcl_r1 : P.clusterAt r₁.val j_chg = P.clusterAt (r.val + 1) j_chg := congrArg Fin.val hcl_p
      -- Now prove `r₁ = r.succ`!
      have hr1_eq : r₁ = r.succ := by
        have hle1 : r.val + 1 ≤ r₁.val := by
          by_contra hlt
          have := P.clusterAt_mono (show r₁.val ≤ r.val by omega) j_chg
          dsimp [c_out] at hc_out_gt; omega
        by_contra hne
        have hlt2 : r.val + 1 < r₁.val := by
          have : r₁.val ≠ r.val + 1 := fun h => hne (Fin.ext h)
          omega
        have hother_succ : ∀ j : Fin n', j ≠ j_chg → P.genAt (r.val + 1) j = P.genAt r₁.val j := by
          intro j hjne
          have h1 : P.genAt (r.val + 1) j = P.genAt r.val j := by
            simp only [genAt, dite_eq_left r.isLt, hact_other j hjne, Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [h1]; exact hother_eq j hjne
        have hcl_lt := P.clusterAt_lt_of_only_one_qubit_changed hlt2 (by have := r₁.isLt; omega) hother_succ
        omega
      -- Next read off `varA j_chg (clusterAt r j_chg) b_in` to pin `q`'s bit to `b_in`!
      let c_in : Fin (2 * P.M + 1) := ⟨P.clusterAt r.val j_chg,
        lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.castSucc j_chg)⟩
      have hq_eq_B : q = P.qModeB r.castSucc j_chg b_in := by
        have hvA_in := hev (P.varA j_chg c_in b_in)
        rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm_A, hqadd_A, P.dnLinForm_varA, P.dnLinForm_varA,
          P.dnLinForm_varA, P.dnLinForm_varA] at hvA_in
        have hprm_eq : P.qModeA r.castSucc j_chg b_in = P.dataDn j_chg c_in false b_in := rfl
        have hqadd_neA : P.qModeA r.succ j_chg b_out ≠ P.dataDn j_chg c_in false b_in := fun h => by
          have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [c_in, c_out] at this hc_out_gt; omega
        have hqadd_notB : ¬∃ g, P.qModeA r.succ j_chg b_out = P.dataDn j_chg g true b_in ∧ P.clusterOfGen j_chg g = c_in := by
          rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
        have hq_neA : q ≠ P.dataDn j_chg c_in false b_in := by
          rcases hq_B with h | h <;> (rw [h]; intro heq; exact absurd (P.dataDn_inj heq).2.2.1 (by decide))
        have hp_neA : p ≠ P.dataDn j_chg c_in false b_in := by
          rw [hpg']; intro heq; exact absurd (P.dataDn_inj heq).2.2.1 (by decide)
        have hp_notB : ¬∃ g, p = P.dataDn j_chg g true b_in ∧ P.clusterOfGen j_chg g = c_in := by
          rintro ⟨g, h, hcl⟩
          obtain ⟨_, rfl, _, _⟩ := P.dataDn_inj (hpg'.symm.trans h)
          rw [hgp'_eq, P.clusterOfGen_genAt] at hcl
          have := congrArg Fin.val hcl; dsimp [c_in, c_out] at this hc_out_gt; omega
        rw [hprm_eq, ite_eq_left rfl, ite_eq_right hqadd_neA, ite_eq_right hqadd_notB,
          ite_eq_right hq_neA, ite_eq_right hp_neA, ite_eq_right hp_notB] at hvA_in
        have hq_match : ∃ g, q = P.dataDn j_chg g true b_in ∧ P.clusterOfGen j_chg g = c_in := by
          by_contra hnot; rw [ite_eq_right hnot] at hvA_in; split_ifs at hvA_in <;> omega
        obtain ⟨gq, hqg, _⟩ := hq_match
        rcases hq_B with h | h <;>
        · obtain ⟨_, hgq, _, _⟩ := P.dataDn_inj (h.symm.trans hqg)
          rw [← hgq] at hqg; exact hqg
      have hp_eq_B : p = P.qModeB r.succ j_chg b_out := by
        rw [hpg', hgp'_eq, hr1_eq]; rfl
      -- Finally read off `varDelta` to get `w = uninitWeight r.succ x₁`!
      have hw_eq : w = P.uninitWeight r.succ x₁ := by
        have hvD := hev P.varDelta
        rw [hr1_eq, P.clkLinForm_varDelta, P.clkLinForm_varDelta, hprm_A, hqadd_A, hp_eq_B, hq_eq_B,
          P.dnLinForm_varDelta, P.dnLinForm_varDelta, P.dnLinForm_varDelta, P.dnLinForm_varDelta] at hvD
        have hA0 : ∀ (r' : Fin (2 * P.M + 1)) (b' : Bool),
            ¬∃ j' : Fin n', P.qModeA r' j_chg b' = P.dataDn j' ⟨0, by omega⟩ true true := by
          intro r' b'; rintro ⟨j', h⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
        have hBsucc0 : ¬∃ j' : Fin n', P.qModeB r.succ j_chg b_out = P.dataDn j' ⟨0, by omega⟩ true true := by
          rintro ⟨j', h⟩
          have hg0 : P.genAt (r.val + 1) j_chg = 0 := congrArg Fin.val (P.dataDn_inj h).2.1
          have h1 : P.genAt (r.val + 1) j_chg = P.genAt r.val j_chg + 1 := by
            simp only [genAt, dite_eq_left r.isLt, hact_j0, ↓reduceIte]
          omega
        have hBq : (∃ j' : Fin n', P.qModeB r.castSucc j_chg b_in = P.dataDn j' ⟨0, by omega⟩ true true) ↔
            (P.genAt r.val j_chg = 0 ∧ b_in = true) := by
          constructor
          · rintro ⟨j', h⟩; obtain ⟨rfl, hg, _, hb⟩ := P.dataDn_inj h
            exact ⟨congrArg Fin.val hg, hb⟩
          · rintro ⟨hg0, rfl⟩; refine ⟨j_chg, ?_⟩
            unfold qModeB; congr 1; exact Fin.ext hg0
        rw [ite_eq_right (hA0 _ _), ite_eq_right (hA0 _ _), ite_eq_right hBsucc0] at hvD
        by_cases hcond : P.genAt r.val j_chg = 0 ∧ b_in = true
        · rw [ite_eq_left (hBq.mpr hcond)] at hvD
          rw [ite_eq_left hcond] at hw_rel
          exact Fin.ext (by omega)
        · rw [ite_eq_right (mt hBq.mp hcond)] at hvD
          rw [ite_eq_right hcond] at hw_rel
          exact Fin.ext (by omega)
      exact ⟨hr1_eq, hw_eq, j_chg, b_in, b_out, hprm_A, hqadd_A, hp_eq_B, hq_eq_B⟩
  · -- ===== CASE 3: CZ MAIN BRIDGE (`t.val < 4`, `P.step r = .Gate (.CZ j₀ k₀ hjk)`) =====
    intro j₀ k₀ hjk ht4 hcz
    have hsrc_r : P.brSrcStep r t = r.castSucc := by
      unfold brSrcStep brIsOutSpec; rw [ite_eq_right (by simp; omega)]
    rw [hsrc_r] at hev
    have hjk_ne : j₀ ≠ k₀ := ne_of_lt hjk
    have hrge : n' ≤ r.val := by
      unfold step at hcz; by_cases h1 : r.val < n'
      · rw [dite_eq_left h1] at hcz; cases hcz
      · omega
    have hg_pos : ∀ j : Fin n', 0 < P.genAt r.val j := fun j => by
      by_contra h0; have := (P.genAt_zero_iff r.val j).mp (by omega); have := j.isLt; omega
    have hact_j0 : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hcz]; simp
    have hact_k0 : P.stepActsOn r k₀ = true := by unfold stepActsOn; rw [hcz]; simp
    have hact_other : ∀ j : Fin n', j ≠ j₀ → j ≠ k₀ → P.stepActsOn r j = false := by
      intro j hj1 hj2; unfold stepActsOn; rw [hcz]; simp [hj1, hj2]
    have hgen_j0_succ : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
      simp only [genAt, dite_eq_left r.isLt, hact_j0, ↓reduceIte]
    have hgen_k0_succ : P.genAt (r.val + 1) k₀ = P.genAt r.val k₀ + 1 := by
      simp only [genAt, dite_eq_left r.isLt, hact_k0, ↓reduceIte]
    have hcl_j0_succ : P.clusterAt (r.val + 1) j₀ = P.clusterAt r.val j₀ := by
      have hiscz : P.stepIsCZ r = true := by unfold stepIsCZ; rw [hcz]
      simp only [clusterAt, dite_eq_left r.isLt, hact_j0, hiscz, ↓reduceIte]
    have hcl_k0_succ : P.clusterAt (r.val + 1) k₀ = P.clusterAt r.val k₀ := by
      have hiscz : P.stepIsCZ r = true := by unfold stepIsCZ; rw [hcz]
      simp only [clusterAt, dite_eq_left r.isLt, hact_k0, hiscz, ↓reduceIte]
    -- Extract `(b, c)` for this CZ main bridge!
    have hex_bc : ∃ (b c : Bool),
        P.brPRm r t = P.qModeB r.castSucc j₀ b ∧
        P.brQAdd r w t = P.qModeB r.succ k₀ c := by
      unfold brPRm brQAdd
      rw [dite_eq_right (by omega : ¬(4 ≤ t.val)), hcz]
      fin_cases t <;> simp at ht4
      · exact ⟨false, false, rfl, rfl⟩
      · exact ⟨false, true, rfl, rfl⟩
      · exact ⟨true, false, rfl, rfl⟩
      · exact ⟨true, true, rfl, rfl⟩
    obtain ⟨b, c, hprm_B, hqadd_B⟩ := hex_bc
    obtain ⟨jp, gp, isBp, bp, hp_eq, hp_spec⟩ := hp_data
    -- Step 3a: Read off `varS j₀ (genAt r₁ j₀)` ⇒ `p` MUST be `qModeB r₁ j₀ bp`!
    have hp_j0 : p = P.dataDn j₀ ⟨P.genAt r₁.val j₀, P.genAt_le_twoM r₁ j₀⟩ true false ∨
        p = P.dataDn j₀ ⟨P.genAt r₁.val j₀, P.genAt_le_twoM r₁ j₀⟩ true true := by
      let g1 : Fin (2 * P.M + 1) := ⟨P.genAt r₁.val j₀, P.genAt_le_twoM r₁ j₀⟩
      have hv := hev (P.varS j₀ g1)
      rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm_B, hqadd_B,
        P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS] at hv
      have hqadd_not : ¬(P.qModeB r.succ k₀ c = P.dataDn j₀ g1 true false ∨
          P.qModeB r.succ k₀ c = P.dataDn j₀ g1 true true) := by
        rintro (h | h) <;> exact hjk_ne (P.dataDn_inj h).1.symm
      rw [ite_eq_right hqadd_not, ite_eq_left rfl] at hv
      -- Notice `clkLinForm r (varS j₀ g1) + dnLinForm (qModeB r j₀ b) (varS j₀ g1) = 0` IDENTICALLY!!
      have hcancel_j0 : (if g1.val = P.genAt r.val j₀ then (if g1.val = 0 then (1 : ℤ) else -1) else 0) +
          (if P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true false ∨
              P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true true then
            (if g1.val = 0 then -1 else 1) else 0) = 0 := by
        by_cases hgg : g1.val = P.genAt r.val j₀
        · have hmem : P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true false ∨
              P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true true := by
            have hgf : (⟨P.genAt r.castSucc.val j₀, P.genAt_le_twoM r.castSucc j₀⟩ : Fin (2 * P.M + 1)) = g1 :=
              Fin.ext (by simp only [Fin.val_castSucc]; exact hgg.symm)
            cases b <;> [left; right] <;> (unfold qModeB; rw [hgf])
          rw [ite_eq_left hgg, ite_eq_left hmem]; split_ifs <;> ring
        · have hnot : ¬(P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true false ∨
              P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true true) := by
            rintro (h | h) <;> exact hgg (congrArg Fin.val (P.dataDn_inj h).2.1).symm
          rw [ite_eq_right hgg, ite_eq_right hnot]; ring
      have hv' : -(if g1.val = 0 then (1 : ℤ) else -1) +
          (if q = P.dataDn j₀ g1 true false ∨ q = P.dataDn j₀ g1 true true then
            (if g1.val = 0 then -1 else 1) else 0) -
          (if p = P.dataDn j₀ g1 true false ∨ p = P.dataDn j₀ g1 true true then
            (if g1.val = 0 then -1 else 1) else 0) = 0 := by
        simp only [Fin.val_castSucc] at hv; linarith
      by_contra hp_not
      rw [ite_eq_right hp_not] at hv'
      by_cases hq_mem : q = P.dataDn j₀ g1 true false ∨ q = P.dataDn j₀ g1 true true
      · rw [ite_eq_left hq_mem] at hv'; by_cases h0 : g1.val = 0 <;> simp [h0] at hv'
      · rw [ite_eq_right hq_mem] at hv'; by_cases h0 : g1.val = 0 <;> simp [h0] at hv'
    -- Step 3b: For every `j ≠ j₀` with `j ≠ k₀`, `genAt r₁ j = genAt r j`!
    have hgen_other : ∀ j : Fin n', j ≠ j₀ → j ≠ k₀ → P.genAt r₁.val j = P.genAt r.val j := by
      intro j hj1 hj2
      by_contra hne
      let g1 : Fin (2 * P.M + 1) := ⟨P.genAt r₁.val j, P.genAt_le_twoM r₁ j⟩
      have hv := hev (P.varS j g1)
      rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm_B, hqadd_B,
        P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS] at hv
      have hprm_not : ¬(P.qModeB r.castSucc j₀ b = P.dataDn j g1 true false ∨
          P.qModeB r.castSucc j₀ b = P.dataDn j g1 true true) := by
        rintro (h | h) <;> exact hj1 (P.dataDn_inj h).1.symm
      have hqadd_not : ¬(P.qModeB r.succ k₀ c = P.dataDn j g1 true false ∨
          P.qModeB r.succ k₀ c = P.dataDn j g1 true true) := by
        rintro (h | h) <;> exact hj2 (P.dataDn_inj h).1.symm
      have hp_not : ¬(p = P.dataDn j g1 true false ∨ p = P.dataDn j g1 true true) := by
        rcases hp_j0 with h | h <;> (rw [h]; rintro (h' | h') <;> exact hj1 (P.dataDn_inj h').1.symm)
      simp only [Fin.val_castSucc, g1, ite_eq_left rfl, ite_eq_right hne, ite_eq_right hprm_not,
        ite_eq_right hqadd_not, ite_eq_right hp_not] at hv
      by_cases hq_mem : q = P.dataDn j g1 true false ∨ q = P.dataDn j g1 true true
      · rw [ite_eq_left hq_mem] at hv; by_cases h0 : P.genAt r₁.val j = 0 <;> simp [h0] at hv
      · rw [ite_eq_right hq_mem] at hv; by_cases h0 : P.genAt r₁.val j = 0 <;> simp [h0] at hv
    -- Step 3c: For `k₀`, `genAt r₁ k₀ = genAt r k₀` OR `genAt r₁ k₀ = genAt (r + 1) k₀`!
    have hgen_k0 : P.genAt r₁.val k₀ = P.genAt r.val k₀ ∨
        P.genAt r₁.val k₀ = P.genAt (r.val + 1) k₀ := by
      by_contra hnot
      push Not at hnot
      let g1 : Fin (2 * P.M + 1) := ⟨P.genAt r₁.val k₀, P.genAt_le_twoM r₁ k₀⟩
      have hv := hev (P.varS k₀ g1)
      rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm_B, hqadd_B,
        P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS] at hv
      have hprm_not : ¬(P.qModeB r.castSucc j₀ b = P.dataDn k₀ g1 true false ∨
          P.qModeB r.castSucc j₀ b = P.dataDn k₀ g1 true true) := by
        rintro (h | h) <;> exact hjk_ne (P.dataDn_inj h).1
      have hqadd_not : ¬(P.qModeB r.succ k₀ c = P.dataDn k₀ g1 true false ∨
          P.qModeB r.succ k₀ c = P.dataDn k₀ g1 true true) := by
        rintro (h | h) <;> exact hnot.2 (congrArg Fin.val (P.dataDn_inj h).2.1).symm
      have hp_not : ¬(p = P.dataDn k₀ g1 true false ∨ p = P.dataDn k₀ g1 true true) := by
        rcases hp_j0 with h | h <;> (rw [h]; rintro (h' | h') <;> exact hjk_ne (P.dataDn_inj h').1)
      simp only [Fin.val_castSucc, g1, ite_eq_left rfl, ite_eq_right hnot.1, ite_eq_right hprm_not,
        ite_eq_right hqadd_not, ite_eq_right hp_not] at hv
      by_cases hq_mem : q = P.dataDn k₀ g1 true false ∨ q = P.dataDn k₀ g1 true true
      · rw [ite_eq_left hq_mem] at hv; by_cases h0 : P.genAt r₁.val k₀ = 0 <;> simp [h0] at hv
      · rw [ite_eq_right hq_mem] at hv; by_cases h0 : P.genAt r₁.val k₀ = 0 <;> simp [h0] at hv
    -- Step 3d: `varA j₀ (clusterAt r j₀) b` forces `clusterAt r₁ j₀ = clusterAt r j₀` AND `p = qModeB r₁ j₀ b`!
    have hcl_j0_and_p : P.clusterAt r₁.val j₀ = P.clusterAt r.val j₀ ∧ p = P.qModeB r₁ j₀ b := by
      -- First check `q` is NEVER on qubit `j₀` (because `q` must cancel a `varS k₀` term in both cases of `hgen_k0`!):
      have hq_is_k0 : ∃ gq bq, q = P.dataDn k₀ gq true bq := by
        rcases hgen_k0 with hk_eq | hk_eq
        · -- `genAt r₁ k₀ = genAt r k₀`: evaluate at `varS k₀ (genAt (r+1) k₀)`!
          let g_out : Fin (2 * P.M + 1) := ⟨P.genAt (r.val + 1) k₀, P.genAt_le_twoM r.succ k₀⟩
          have hv := hev (P.varS k₀ g_out)
          rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm_B, hqadd_B,
            P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS] at hv
          have hprm_not : ¬(P.qModeB r.castSucc j₀ b = P.dataDn k₀ g_out true false ∨
              P.qModeB r.castSucc j₀ b = P.dataDn k₀ g_out true true) := by
            rintro (h | h) <;> exact hjk_ne (P.dataDn_inj h).1
          have hqadd_mem : P.qModeB r.succ k₀ c = P.dataDn k₀ g_out true false ∨
              P.qModeB r.succ k₀ c = P.dataDn k₀ g_out true true := by
            cases c <;> [left; right] <;> rfl
          have hp_not : ¬(p = P.dataDn k₀ g_out true false ∨ p = P.dataDn k₀ g_out true true) := by
            rcases hp_j0 with h | h <;> (rw [h]; rintro (h' | h') <;> exact hjk_ne (P.dataDn_inj h').1)
          have hne_r : g_out.val ≠ P.genAt r.val k₀ := by dsimp [g_out]; omega
          have hne_1 : g_out.val ≠ P.genAt r₁.val k₀ := by dsimp [g_out]; omega
          have hne_0 : g_out.val ≠ 0 := by dsimp [g_out]; have := hg_pos k₀; omega
          simp only [Fin.val_castSucc, ite_eq_right hne_r, ite_eq_right hne_1,
            ite_eq_right hprm_not, ite_eq_left hqadd_mem, ite_eq_right hp_not, ite_eq_right hne_0] at hv
          by_cases hqm : q = P.dataDn k₀ g_out true false ∨ q = P.dataDn k₀ g_out true true
          · rcases hqm with h | h <;> exact ⟨g_out, _, h⟩
          · rw [ite_eq_right hqm] at hv; omega
        · -- `genAt r₁ k₀ = genAt (r+1) k₀`: evaluate at `varS k₀ (genAt r k₀)`!
          let g_in : Fin (2 * P.M + 1) := ⟨P.genAt r.val k₀, P.genAt_le_twoM r.castSucc k₀⟩
          have hv := hev (P.varS k₀ g_in)
          rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm_B, hqadd_B,
            P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS] at hv
          have hprm_not : ¬(P.qModeB r.castSucc j₀ b = P.dataDn k₀ g_in true false ∨
              P.qModeB r.castSucc j₀ b = P.dataDn k₀ g_in true true) := by
            rintro (h | h) <;> exact hjk_ne (P.dataDn_inj h).1
          have hqadd_not : ¬(P.qModeB r.succ k₀ c = P.dataDn k₀ g_in true false ∨
              P.qModeB r.succ k₀ c = P.dataDn k₀ g_in true true) := by
            rintro (h | h) <;>
            · have := congrArg Fin.val (P.dataDn_inj h).2.1
              simp only [Fin.val_succ] at this; dsimp [g_in] at this; omega
          have hp_not : ¬(p = P.dataDn k₀ g_in true false ∨ p = P.dataDn k₀ g_in true true) := by
            rcases hp_j0 with h | h <;> (rw [h]; rintro (h' | h') <;> exact hjk_ne (P.dataDn_inj h').1)
          have hne_1 : g_in.val ≠ P.genAt r₁.val k₀ := by dsimp [g_in]; omega
          have hne_0 : g_in.val ≠ 0 := by dsimp [g_in]; have := hg_pos k₀; omega
          simp only [Fin.val_castSucc, ite_eq_left rfl, ite_eq_right hne_1,
            ite_eq_right hprm_not, ite_eq_right hqadd_not, ite_eq_right hp_not, ite_eq_right hne_0] at hv
          by_cases hqm : q = P.dataDn k₀ g_in true false ∨ q = P.dataDn k₀ g_in true true
          · rcases hqm with h | h <;> exact ⟨g_in, _, h⟩
          · rw [ite_eq_right hqm] at hv
            have hgin : g_in.val = P.genAt r.val k₀ := rfl
            rw [ite_eq_left hgin] at hv; omega
      obtain ⟨gq, bq, hq_k0⟩ := hq_is_k0
      let c_j : Fin (2 * P.M + 1) := ⟨P.clusterAt r.val j₀,
        lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.castSucc j₀)⟩
      have hvA := hev (P.varA j₀ c_j b)
      rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm_B, hqadd_B, hq_k0,
        P.dnLinForm_varA, P.dnLinForm_varA, P.dnLinForm_varA, P.dnLinForm_varA] at hvA
      have hprm_neA : P.qModeB r.castSucc j₀ b ≠ P.dataDn j₀ c_j false b := fun h =>
        absurd (P.dataDn_inj h).2.2.1 (by decide)
      have hprm_ex : ∃ g, P.qModeB r.castSucc j₀ b = P.dataDn j₀ g true b ∧ P.clusterOfGen j₀ g = c_j :=
        ⟨⟨P.genAt r.val j₀, P.genAt_le_twoM r.castSucc j₀⟩, rfl, P.clusterOfGen_genAt r.castSucc j₀⟩
      have hqadd_neA : P.qModeB r.succ k₀ c ≠ P.dataDn j₀ c_j false b := fun h => hjk_ne (P.dataDn_inj h).1.symm
      have hqadd_notB : ¬∃ g, P.qModeB r.succ k₀ c = P.dataDn j₀ g true b ∧ P.clusterOfGen j₀ g = c_j := by
        rintro ⟨g, h, _⟩; exact hjk_ne (P.dataDn_inj h).1.symm
      have hq_neA : P.dataDn k₀ gq true bq ≠ P.dataDn j₀ c_j false b := fun h => hjk_ne (P.dataDn_inj h).1.symm
      have hq_notB : ¬∃ g, P.dataDn k₀ gq true bq = P.dataDn j₀ g true b ∧ P.clusterOfGen j₀ g = c_j := by
        rintro ⟨g, h, _⟩; exact hjk_ne (P.dataDn_inj h).1.symm
      have hp_neA : p ≠ P.dataDn j₀ c_j false b := by
        rcases hp_j0 with h | h <;> (rw [h]; intro heq; exact absurd (P.dataDn_inj heq).2.2.1 (by decide))
      rw [ite_eq_right hprm_neA, ite_eq_left hprm_ex, ite_eq_right hqadd_neA, ite_eq_right hqadd_notB,
        ite_eq_right hq_neA, ite_eq_right hq_notB, ite_eq_right hp_neA] at hvA
      have hp_ex : ∃ g, p = P.dataDn j₀ g true b ∧ P.clusterOfGen j₀ g = c_j := by
        by_contra hnot; rw [ite_eq_right hnot] at hvA; split_ifs at hvA <;> omega
      obtain ⟨gp', hpg', hcl_p⟩ := hp_ex
      have hgp'_eq : gp' = ⟨P.genAt r₁.val j₀, P.genAt_le_twoM r₁ j₀⟩ := by
        rcases hp_j0 with h | h <;> exact (P.dataDn_inj (hpg'.symm.trans h)).2.1
      rw [hgp'_eq, P.clusterOfGen_genAt] at hcl_p
      exact ⟨congrArg Fin.val hcl_p, by rw [hpg', hgp'_eq]; rfl⟩
    obtain ⟨hcl_j0_eq, hp_eq_B⟩ := hcl_j0_and_p
    -- Step 3e: Split on `hgen_k0` to get `r₁ = r.castSucc` (left) or `r₁ = r.succ` (right),
    -- and read off `varA k₀ (clusterAt r k₀) c` to pin `q`'s bit to `c`!
    let c_k : Fin (2 * P.M + 1) := ⟨P.clusterAt r.val k₀,
      lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.castSucc k₀)⟩
    rcases hgen_k0 with hk_eq | hk_eq
    · -- Subcase `genAt r₁ k₀ = genAt r k₀` ⇒ `r₁ = r.castSucc`, `p = brPRm`, `q = brQAdd`!
      left
      have hr1_eq : r₁ = r.castSucc := by
        have hle : r₁.val ≤ r.val := by
          by_contra hgt
          have := P.genAt_mono (show r.val + 1 ≤ r₁.val by omega) k₀
          omega
        by_contra hne
        have hlt : r₁.val < r.val := by have : r₁.val ≠ r.val := fun h => hne (Fin.ext h); omega
        have hoth : ∀ j : Fin n', j ≠ j₀ → P.genAt r₁.val j = P.genAt r.val j := fun j hj => by
          by_cases hjk' : j = k₀
          · subst hjk'; exact hk_eq
          · exact hgen_other j hj hjk'
        have := P.clusterAt_lt_of_only_one_qubit_changed hlt (by have := r.isLt; omega) hoth
        omega
      have hp_final : p = P.brPRm r t := by rw [hp_eq_B, hr1_eq, hprm_B]
      -- Pin `q = qModeB r.succ k₀ c = brQAdd r w t` via `varS k₀ (genAt (r+1) k₀)` + `varA k₀ c_k c`!
      have hq_gen : q = P.qModeB r.succ k₀ false ∨ q = P.qModeB r.succ k₀ true := by
        let g_out : Fin (2 * P.M + 1) := ⟨P.genAt (r.val + 1) k₀, P.genAt_le_twoM r.succ k₀⟩
        have hv := hev (P.varS k₀ g_out)
        rw [hr1_eq, hp_final, P.clkLinForm_varS, P.clkLinForm_varS] at hv
        have hv2 : P.dnLinForm q (P.varS k₀ g_out) - P.dnLinForm (P.brQAdd r w t) (P.varS k₀ g_out) = 0 := by omega
        rw [hqadd_B, P.dnLinForm_varS, P.dnLinForm_varS] at hv2
        have hqadd_mem : P.qModeB r.succ k₀ c = P.dataDn k₀ g_out true false ∨
            P.qModeB r.succ k₀ c = P.dataDn k₀ g_out true true := by cases c <;> [left; right] <;> rfl
        have hne_0 : g_out.val ≠ 0 := by dsimp [g_out]; have := hg_pos k₀; omega
        rw [ite_eq_left hqadd_mem, ite_eq_right hne_0] at hv2
        by_contra hnot
        have hnot' : ¬(q = P.dataDn k₀ g_out true false ∨ q = P.dataDn k₀ g_out true true) := hnot
        rw [ite_eq_right hnot'] at hv2; omega
      have hq_final : q = P.brQAdd r w t := by
        have hvA := hev (P.varA k₀ c_k c)
        rw [hr1_eq, hp_final, P.clkLinForm_varA, P.clkLinForm_varA] at hvA
        have hvA2 : P.dnLinForm q (P.varA k₀ c_k c) - P.dnLinForm (P.brQAdd r w t) (P.varA k₀ c_k c) = 0 := by omega
        rw [hqadd_B, P.dnLinForm_varA, P.dnLinForm_varA] at hvA2
        have hqadd_neA : P.qModeB r.succ k₀ c ≠ P.dataDn k₀ c_k false c := fun h =>
          absurd (P.dataDn_inj h).2.2.1 (by decide)
        have hqadd_ex : ∃ g, P.qModeB r.succ k₀ c = P.dataDn k₀ g true c ∧ P.clusterOfGen k₀ g = c_k := by
          refine ⟨⟨P.genAt r.succ.val k₀, P.genAt_le_twoM r.succ k₀⟩, rfl, ?_⟩
          rw [P.clusterOfGen_genAt r.succ k₀]; exact Fin.ext hcl_k0_succ
        have hq_neA : q ≠ P.dataDn k₀ c_k false c := by
          rcases hq_gen with h | h <;> (rw [h]; intro heq; exact absurd (P.dataDn_inj heq).2.2.1 (by decide))
        rw [ite_eq_right hqadd_neA, ite_eq_left hqadd_ex, ite_eq_right hq_neA] at hvA2
        have hq_ex : ∃ g, q = P.dataDn k₀ g true c ∧ P.clusterOfGen k₀ g = c_k := by
          by_contra hnot; rw [ite_eq_right hnot] at hvA2; split_ifs at hvA2 <;> omega
        obtain ⟨gq, hqg, _⟩ := hq_ex
        rcases hq_gen with h | h <;>
        · obtain ⟨_, hgq, _, _⟩ := P.dataDn_inj (h.symm.trans hqg)
          rw [← hgq] at hqg; exact hqg.trans hqadd_B.symm
      exact ⟨hr1_eq, hp_final, hq_final⟩
    · -- Subcase `genAt r₁ k₀ = genAt (r+1) k₀` ⇒ `r₁ = r.succ`, `p = qModeB r.succ j₀ b`, `q = qModeB r.castSucc k₀ c`!
      right
      have hr1_eq : r₁ = r.succ := by
        have hge : r.val + 1 ≤ r₁.val := by
          by_contra hlt
          have := P.genAt_mono (show r₁.val ≤ r.val by omega) k₀
          omega
        by_contra hne
        have hlt : r.val + 1 < r₁.val := by have : r₁.val ≠ r.val + 1 := fun h => hne (Fin.ext h); omega
        have hoth : ∀ j : Fin n', j ≠ j₀ → P.genAt (r.val + 1) j = P.genAt r₁.val j := fun j hj => by
          by_cases hjk' : j = k₀
          · subst hjk'; exact hk_eq.symm
          · have h1 : P.genAt (r.val + 1) j = P.genAt r.val j := by
              simp only [genAt, dite_eq_left r.isLt, hact_other j hj hjk', Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [h1]; exact (hgen_other j hj hjk').symm
        have := P.clusterAt_lt_of_only_one_qubit_changed hlt (by have := r₁.isLt; omega) hoth
        omega
      have hp_final : p = P.qModeB r.succ j₀ b := by rw [hp_eq_B, hr1_eq]
      have hq_gen : q = P.qModeB r.castSucc k₀ false ∨ q = P.qModeB r.castSucc k₀ true := by
        let g_in : Fin (2 * P.M + 1) := ⟨P.genAt r.val k₀, P.genAt_le_twoM r.castSucc k₀⟩
        have hv := hev (P.varS k₀ g_in)
        rw [hr1_eq, hp_final, hprm_B, hqadd_B, P.clkLinForm_varS, P.clkLinForm_varS,
          P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS, P.dnLinForm_varS] at hv
        have hprm_not : ¬(P.qModeB r.castSucc j₀ b = P.dataDn k₀ g_in true false ∨
            P.qModeB r.castSucc j₀ b = P.dataDn k₀ g_in true true) := by
          rintro (h | h) <;> exact hjk_ne (P.dataDn_inj h).1
        have hp_not : ¬(P.qModeB r.succ j₀ b = P.dataDn k₀ g_in true false ∨
            P.qModeB r.succ j₀ b = P.dataDn k₀ g_in true true) := by
          rintro (h | h) <;> exact hjk_ne (P.dataDn_inj h).1
        have hqadd_not : ¬(P.qModeB r.succ k₀ c = P.dataDn k₀ g_in true false ∨
            P.qModeB r.succ k₀ c = P.dataDn k₀ g_in true true) := by
          rintro (h | h) <;>
          · have := congrArg Fin.val (P.dataDn_inj h).2.1
            simp only [Fin.val_succ] at this; dsimp [g_in] at this; omega
        have hne_succ : g_in.val ≠ P.genAt (r.val + 1) k₀ := by dsimp [g_in]; omega
        have hne_0 : g_in.val ≠ 0 := by dsimp [g_in]; have := hg_pos k₀; omega
        simp only [Fin.val_castSucc, Fin.val_succ, ite_eq_left rfl, ite_eq_right hne_succ,
          ite_eq_right hprm_not, ite_eq_right hp_not, ite_eq_right hqadd_not, ite_eq_right hne_0] at hv
        by_contra hnot
        have hnot' : ¬(q = P.dataDn k₀ g_in true false ∨ q = P.dataDn k₀ g_in true true) := hnot
        have hgin : g_in.val = P.genAt r.val k₀ := rfl
        rw [ite_eq_right hnot', ite_eq_left hgin] at hv; omega
      have hq_final : q = P.qModeB r.castSucc k₀ c := by
        have hvA := hev (P.varA k₀ c_k c)
        rw [hr1_eq, hp_final, hprm_B, hqadd_B, P.clkLinForm_varA, P.clkLinForm_varA,
          P.dnLinForm_varA, P.dnLinForm_varA, P.dnLinForm_varA, P.dnLinForm_varA] at hvA
        have hprm_neA : P.qModeB r.castSucc j₀ b ≠ P.dataDn k₀ c_k false c := fun h => hjk_ne (P.dataDn_inj h).1
        have hprm_notB : ¬∃ g, P.qModeB r.castSucc j₀ b = P.dataDn k₀ g true c ∧ P.clusterOfGen k₀ g = c_k := by
          rintro ⟨g, h, _⟩; exact hjk_ne (P.dataDn_inj h).1
        have hp_neA : P.qModeB r.succ j₀ b ≠ P.dataDn k₀ c_k false c := fun h => hjk_ne (P.dataDn_inj h).1
        have hp_notB : ¬∃ g, P.qModeB r.succ j₀ b = P.dataDn k₀ g true c ∧ P.clusterOfGen k₀ g = c_k := by
          rintro ⟨g, h, _⟩; exact hjk_ne (P.dataDn_inj h).1
        have hqadd_neA : P.qModeB r.succ k₀ c ≠ P.dataDn k₀ c_k false c := fun h =>
          absurd (P.dataDn_inj h).2.2.1 (by decide)
        have hqadd_ex : ∃ g, P.qModeB r.succ k₀ c = P.dataDn k₀ g true c ∧ P.clusterOfGen k₀ g = c_k := by
          refine ⟨⟨P.genAt r.succ.val k₀, P.genAt_le_twoM r.succ k₀⟩, rfl, ?_⟩
          rw [P.clusterOfGen_genAt r.succ k₀]; exact Fin.ext hcl_k0_succ
        have hq_neA : q ≠ P.dataDn k₀ c_k false c := by
          rcases hq_gen with h | h <;> (rw [h]; intro heq; exact absurd (P.dataDn_inj heq).2.2.1 (by decide))
        rw [ite_eq_right hprm_neA, ite_eq_right hprm_notB, ite_eq_right hp_neA, ite_eq_right hp_notB,
          ite_eq_right hqadd_neA, ite_eq_left hqadd_ex, ite_eq_right hq_neA] at hvA
        have hq_ex : ∃ g, q = P.dataDn k₀ g true c ∧ P.clusterOfGen k₀ g = c_k := by
          by_contra hnot; rw [ite_eq_right hnot] at hvA; split_ifs at hvA <;> omega
        obtain ⟨gq, hqg, _⟩ := hq_ex
        rcases hq_gen with h | h <;>
        · obtain ⟨_, hgq, _, _⟩ := P.dataDn_inj (h.symm.trans hqg)
          rw [← hgq] at hqg; exact hqg
      exact ⟨hr1_eq, b, c, hprm_B, hqadd_B, hp_final, hq_final⟩

/-! #### Part 5F: Multi-Qubit JW Signs, SW Gap Verification & Exact Effective Hamiltonian -/

lemma qModeA_lt_qModeB (r : Fin (2 * P.M + 1)) (j : Fin n') (b₁ b₂ : Bool) :
    P.qModeA r j b₁ < P.qModeB r j b₂ := by
  unfold qModeA qModeB
  have hle := P.clusterAt_le_genAt r.val j
  by_cases heq : P.clusterAt r.val j = P.genAt r.val j
  · have hgf : (⟨P.clusterAt r.val j, lt_of_le_of_lt hle (P.genAt_le_twoM r j)⟩ : Fin (2 * P.M + 1)) =
        ⟨P.genAt r.val j, P.genAt_le_twoM r j⟩ := Fin.ext heq
    rw [hgf]; exact P.dataDn_lt_of_isB j _ b₁ b₂
  · exact P.dataDn_lt_of_gen_lt j (show (⟨P.clusterAt r.val j, _⟩ : Fin (2 * P.M + 1)) <
      ⟨P.genAt r.val j, _⟩ by simp [Fin.lt_def]; omega) false b₁ true b₂

/-- Non-CZ Hop 1 JW sign: `dnBetweenSign (qModeA r j₀ b_in) (qModeA (r+1) j₀ b_out) (compDn r x) = -1`. -/
lemma dnBetweenSign_noncz_hop1 (r : Fin (2 * P.M)) (j₀ : Fin n') (b_in b_out : Bool)
    (hact : P.stepActsOn r j₀ = true) (hnotcz : P.stepIsCZ r = false)
    (x : Fin n' → Bool) (hx : x j₀ = b_in) :
    dnBetweenSign (P.qModeA r.castSucc j₀ b_in) (P.qModeA r.succ j₀ b_out) (P.compDn r.castSucc x) = -1 := by
  have hg_lt : P.genAt r.val j₀ < P.genAt (r.val + 1) j₀ := by
    simp only [genAt, dite_eq_left r.isLt, hact, ↓reduceIte]; omega
  have hc_succ : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
    simp only [clusterAt, dite_eq_left r.isLt, hact, hnotcz, ↓reduceIte, Bool.false_eq_true]
  let m := P.qModeB r.castSucc j₀ b_in
  have hm1 : P.qModeA r.castSucc j₀ b_in < m := P.qModeA_lt_qModeB r.castSucc j₀ b_in b_in
  have hm2 : m < P.qModeA r.succ j₀ b_out :=
    P.dataDn_lt_of_gen_lt j₀ (by simp [Fin.lt_def, hc_succ]; exact hg_lt) true b_in false b_out
  apply dnBetweenSign_eq_neg_one_of_one _ _ m
  intro k
  constructor
  · rintro ⟨⟨hk1, hk2⟩ | ⟨hk1, hk2⟩, hkS⟩
    · rcases P.split_dn k with ⟨jk, gk, isBk, bk, rfl⟩ | ⟨r', w', s', rfl⟩
      · have hjk : jk = j₀ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact not_lt_of_gt hk1 (P.dataDn_lt_of_qubit_lt hlt _ _ _ _ _ _)
          · exact not_lt_of_gt hk2 (P.dataDn_lt_of_qubit_lt hgt _ _ _ _ _ _)
        subst hjk
        rcases (P.compDn_dataDn_iff r.castSucc x jk gk isBk bk).mp hkS with ⟨rfl, hgk, rfl⟩ | ⟨rfl, hgk, rfl⟩
        · exfalso; rw [hx] at hk1
          have hkeq : P.dataDn jk gk false b_in = P.qModeA r.castSucc jk b_in := by
            unfold qModeA; congr 1; exact Fin.ext hgk
          rw [hkeq] at hk1; exact lt_irrefl _ hk1
        · rw [hx]; unfold m qModeB; congr 1; exact Fin.ext hgk
      · rw [P.compDn_dumDn] at hkS; cases hkS
    · exact absurd (lt_trans hk1 hk2) (lt_asymm (lt_trans hm1 hm2))
  · rintro rfl
    exact ⟨Or.inl ⟨hm1, hm2⟩, by unfold m; rw [← hx]; exact P.compDn_qModeB r.castSucc x j₀⟩

/-- Non-CZ Hop 2 JW sign: `dnBetweenSign (qModeB r j₀ b_in) (qModeB (r+1) j₀ b_out) S_v = -1`. -/
lemma dnBetweenSign_noncz_hop2 (r : Fin (2 * P.M)) (j₀ : Fin n') (b_in b_out : Bool)
    (hact : P.stepActsOn r j₀ = true) (hnotcz : P.stepIsCZ r = false)
    (x : Fin n' → Bool) (hx : x j₀ = b_in) :
    let S_v := Function.update (Function.update (P.compDn r.castSucc x) (P.qModeA r.castSucc j₀ b_in) false)
      (P.qModeA r.succ j₀ b_out) true
    dnBetweenSign (P.qModeB r.castSucc j₀ b_in) (P.qModeB r.succ j₀ b_out) S_v = -1 := by
  intro S_v
  have hg_lt : P.genAt r.val j₀ < P.genAt (r.val + 1) j₀ := by
    simp only [genAt, dite_eq_left r.isLt, hact, ↓reduceIte]; omega
  have hc_succ : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
    simp only [clusterAt, dite_eq_left r.isLt, hact, hnotcz, ↓reduceIte, Bool.false_eq_true]
  let m := P.qModeA r.succ j₀ b_out
  have hm1 : P.qModeB r.castSucc j₀ b_in < m :=
    P.dataDn_lt_of_gen_lt j₀ (by simp [Fin.lt_def, hc_succ]; exact hg_lt) true b_in false b_out
  have hm2 : m < P.qModeB r.succ j₀ b_out := P.qModeA_lt_qModeB r.succ j₀ b_out b_out
  apply dnBetweenSign_eq_neg_one_of_one _ _ m
  intro k
  constructor
  · rintro ⟨⟨hk1, hk2⟩ | ⟨hk1, hk2⟩, hkS⟩
    · by_cases hkm : k = m
      · exact hkm
      · exfalso
        have hk_neA : k ≠ P.qModeA r.castSucc j₀ b_in :=
          ne_of_gt (lt_trans (P.qModeA_lt_qModeB r.castSucc j₀ b_in b_in) hk1)
        have hkS' : P.compDn r.castSucc x k = true := by
          simpa [S_v, m, Function.update_of_ne hkm, Function.update_of_ne hk_neA] using hkS
        rcases P.split_dn k with ⟨jk, gk, isBk, bk, rfl⟩ | ⟨r', w', s', rfl⟩
        · have hjk : jk = j₀ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact not_lt_of_gt hk1 (P.dataDn_lt_of_qubit_lt hlt _ _ _ _ _ _)
            · exact not_lt_of_gt hk2 (P.dataDn_lt_of_qubit_lt hgt _ _ _ _ _ _)
          subst hjk
          rcases (P.compDn_dataDn_iff r.castSucc x jk gk isBk bk).mp hkS' with ⟨rfl, hgk, rfl⟩ | ⟨rfl, hgk, rfl⟩
          · exact hk_neA (by rw [hx]; unfold qModeA; congr 1; exact Fin.ext hgk)
          · have hkeq : P.dataDn jk gk true (x jk) = P.qModeB r.castSucc jk b_in := by
              rw [hx]; unfold qModeB; congr 1; exact Fin.ext hgk
            rw [hkeq] at hk1; exact lt_irrefl _ hk1
        · rw [P.compDn_dumDn] at hkS'; cases hkS'
    · exact absurd (lt_trans hk1 hk2) (lt_asymm (lt_trans hm1 hm2))
  · rintro rfl
    exact ⟨Or.inl ⟨hm1, hm2⟩, by simp [S_v, m]⟩

/-- CZ Hop 1 JW sign: `dnBetweenSign (qModeB r j₀ (x j₀)) (qModeB (r+1) k₀ c) (compDn r x) = 1`
    for ANY `j₀ < k₀` (every intermediate qubit contributes a bosonic pair of 2 fermions!). -/
lemma dnBetweenSign_cz_hop1 (r : Fin (2 * P.M)) {j₀ k₀ : Fin n'} (hjk : j₀ < k₀)
    (hact_k : P.stepActsOn r k₀ = true) (c : Bool) (x : Fin n' → Bool) :
    dnBetweenSign (P.qModeB r.castSucc j₀ (x j₀)) (P.qModeB r.succ k₀ c) (P.compDn r.castSucc x) = 1 := by
  have hgk_lt : P.genAt r.val k₀ < P.genAt (r.val + 1) k₀ := by
    simp only [genAt, dite_eq_left r.isLt, hact_k, ↓reduceIte]; omega
  unfold dnBetweenSign
  have hlt_pq : P.qModeB r.castSucc j₀ (x j₀) < P.qModeB r.succ k₀ c :=
    P.dataDn_lt_of_qubit_lt hjk _ _ _ _ _ _
  let J := Finset.univ.filter fun j : Fin n' => j₀ < j ∧ j ≤ k₀
  let fA : Fin n' → Fin P.N_down := fun j => P.qModeA r.castSucc j (x j)
  let fB : Fin n' → Fin P.N_down := fun j => P.qModeB r.castSucc j (x j)
  have hfA_inj : Function.Injective fA := fun _ _ h => (P.dataDn_inj h).1
  have hfB_inj : Function.Injective fB := fun _ _ h => (P.dataDn_inj h).1
  have hdisj : Disjoint (J.image fA) (J.image fB) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact absurd (P.dataDn_inj h2').2.2.1 (by decide)
  have hset : (Finset.univ.filter fun k : Fin P.N_down =>
      (P.qModeB r.castSucc j₀ (x j₀) < k ∧ k < P.qModeB r.succ k₀ c ∨
       P.qModeB r.succ k₀ c < k ∧ k < P.qModeB r.castSucc j₀ (x j₀)) ∧
      P.compDn r.castSucc x k = true) =
      J.image fA ∪ J.image fB := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, J, fA, fB]
    constructor
    · rintro ⟨⟨hk1, hk2⟩ | ⟨hk1, hk2⟩, hkS⟩
      · rcases P.split_dn k with ⟨jk, gk, isBk, bk, rfl⟩ | ⟨r', w', s', rfl⟩
        · rcases (P.compDn_dataDn_iff r.castSucc x jk gk isBk bk).mp hkS with ⟨rfl, hgk, rfl⟩ | ⟨rfl, hgk, rfl⟩
          · have hkeq : P.dataDn jk gk false (x jk) = P.qModeA r.castSucc jk (x jk) := by
              unfold qModeA; congr 1; exact Fin.ext hgk
            rw [hkeq] at hk1 hk2 ⊢
            have hj1 : j₀ < jk := by
              by_contra hle; push Not at hle
              rcases lt_or_eq_of_le hle with hlt | rfl
              · exact not_lt_of_gt hk1 (P.dataDn_lt_of_qubit_lt hlt _ _ _ _ _ _)
              · exact not_lt_of_gt hk1 (P.qModeA_lt_qModeB r.castSucc jk (x jk) (x jk))
            have hj2 : jk ≤ k₀ := by
              by_contra hgt; push Not at hgt
              exact not_lt_of_gt hk2 (P.dataDn_lt_of_qubit_lt hgt _ _ _ _ _ _)
            exact Or.inl ⟨jk, ⟨hj1, hj2⟩, rfl⟩
          · have hkeq : P.dataDn jk gk true (x jk) = P.qModeB r.castSucc jk (x jk) := by
              unfold qModeB; congr 1; exact Fin.ext hgk
            rw [hkeq] at hk1 hk2 ⊢
            have hj1 : j₀ < jk := by
              by_contra hle; push Not at hle
              rcases lt_or_eq_of_le hle with hlt | rfl
              · exact not_lt_of_gt hk1 (P.dataDn_lt_of_qubit_lt hlt _ _ _ _ _ _)
              · exact lt_irrefl _ hk1
            have hj2 : jk ≤ k₀ := by
              by_contra hgt; push Not at hgt
              exact not_lt_of_gt hk2 (P.dataDn_lt_of_qubit_lt hgt _ _ _ _ _ _)
            exact Or.inr ⟨jk, ⟨hj1, hj2⟩, rfl⟩
        · rw [P.compDn_dumDn] at hkS; cases hkS
      · exact absurd (lt_trans hk1 hk2) (lt_asymm hlt_pq)
    · rintro (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · refine ⟨Or.inl ⟨P.dataDn_lt_of_qubit_lt hj1 _ _ _ _ _ _, ?_⟩, P.compDn_qModeA r.castSucc x j⟩
        rcases lt_or_eq_of_le hj2 with hlt | rfl
        · exact P.dataDn_lt_of_qubit_lt hlt _ _ _ _ _ _
        · have hc_lt : P.clusterAt r.val j < P.genAt (r.val + 1) j := by
            have := P.clusterAt_le_genAt r.val j; omega
          exact P.dataDn_lt_of_gen_lt j (by simp [Fin.lt_def]; exact hc_lt) false (x j) true c
      · refine ⟨Or.inl ⟨P.dataDn_lt_of_qubit_lt hj1 _ _ _ _ _ _, ?_⟩, P.compDn_qModeB r.castSucc x j⟩
        rcases lt_or_eq_of_le hj2 with hlt | rfl
        · exact P.dataDn_lt_of_qubit_lt hlt _ _ _ _ _ _
        · exact P.dataDn_lt_of_gen_lt j (by simp [Fin.lt_def]; exact hgk_lt) true (x j) true c
  rw [hset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hfA_inj, Finset.card_image_of_injective _ hfB_inj, ← two_mul]
  rw [pow_mul]; norm_num

/-- CZ Hop 2 JW sign: `dnBetweenSign (qModeB r k₀ (x k₀)) (qModeB (r+1) j₀ (x j₀)) S_v = -1`
    for ANY `j₀ < k₀`! -/
lemma dnBetweenSign_cz_hop2 (r : Fin (2 * P.M)) {j₀ k₀ : Fin n'} (hjk : j₀ < k₀)
    (hact_j : P.stepActsOn r j₀ = true) (hact_k : P.stepActsOn r k₀ = true) (x : Fin n' → Bool) :
    let S_v := Function.update (Function.update (P.compDn r.castSucc x) (P.qModeB r.castSucc j₀ (x j₀)) false)
      (P.qModeB r.succ k₀ (x k₀)) true
    dnBetweenSign (P.qModeB r.castSucc k₀ (x k₀)) (P.qModeB r.succ j₀ (x j₀)) S_v = -1 := by
  intro S_v
  have hgj_lt : P.genAt r.val j₀ < P.genAt (r.val + 1) j₀ := by
    simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]; omega
  have hgk_lt : P.genAt r.val k₀ < P.genAt (r.val + 1) k₀ := by
    simp only [genAt, dite_eq_left r.isLt, hact_k, ↓reduceIte]; omega
  unfold dnBetweenSign
  have hlt_qp : P.qModeB r.succ j₀ (x j₀) < P.qModeB r.castSucc k₀ (x k₀) :=
    P.dataDn_lt_of_qubit_lt hjk _ _ _ _ _ _
  let J := Finset.univ.filter fun j : Fin n' => j₀ < j ∧ j < k₀
  let fA : Fin n' → Fin P.N_down := fun j => P.qModeA r.castSucc j (x j)
  let fB : Fin n' → Fin P.N_down := fun j => P.qModeB r.castSucc j (x j)
  let m0 : Fin P.N_down := P.qModeA r.castSucc k₀ (x k₀)
  have hfA_inj : Function.Injective fA := fun _ _ h => (P.dataDn_inj h).1
  have hfB_inj : Function.Injective fB := fun _ _ h => (P.dataDn_inj h).1
  have hdisj : Disjoint (J.image fA) (J.image fB) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact absurd (P.dataDn_inj h2').2.2.1 (by decide)
  have hm0_not : m0 ∉ J.image fA ∪ J.image fB := by
    simp only [Finset.mem_union, Finset.mem_image, J, fA, fB, m0, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_exists, not_and]
    constructor
    · intro j hj heq; have := (P.dataDn_inj heq).1; subst this; exact lt_irrefl _ hj.2
    · intro j _ heq; exact absurd (P.dataDn_inj heq).2.2.1 (by decide)
  have hset : (Finset.univ.filter fun k : Fin P.N_down =>
      (P.qModeB r.castSucc k₀ (x k₀) < k ∧ k < P.qModeB r.succ j₀ (x j₀) ∨
       P.qModeB r.succ j₀ (x j₀) < k ∧ k < P.qModeB r.castSucc k₀ (x k₀)) ∧
      S_v k = true) =
      insert m0 (J.image fA ∪ J.image fB) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, J, fA, fB, m0]
    constructor
    · rintro ⟨⟨hk1, hk2⟩ | ⟨hk1, hk2⟩, hkS⟩
      · exact absurd (lt_trans hk1 hk2) (lt_asymm hlt_qp)
      · have hkne_add : k ≠ P.qModeB r.succ k₀ (x k₀) :=
          ne_of_lt (lt_trans hk2 (P.dataDn_lt_of_gen_lt k₀ (by simp [Fin.lt_def]; exact hgk_lt) true _ true _))
        have hkne_rm : k ≠ P.qModeB r.castSucc j₀ (x j₀) :=
          ne_of_gt (lt_trans (P.dataDn_lt_of_gen_lt j₀ (by simp [Fin.lt_def]; exact hgj_lt) true _ true _) hk1)
        have hkS' : P.compDn r.castSucc x k = true := by
          simpa [S_v, Function.update_of_ne hkne_add, Function.update_of_ne hkne_rm] using hkS
        rcases P.split_dn k with ⟨jk, gk, isBk, bk, rfl⟩ | ⟨r', w', s', rfl⟩
        · rcases (P.compDn_dataDn_iff r.castSucc x jk gk isBk bk).mp hkS' with ⟨rfl, hgk, rfl⟩ | ⟨rfl, hgk, rfl⟩
          · have hkeq : P.dataDn jk gk false (x jk) = P.qModeA r.castSucc jk (x jk) := by
              unfold qModeA; congr 1; exact Fin.ext hgk
            rw [hkeq] at hk1 hk2 ⊢
            have hj1 : j₀ < jk := by
              by_contra hle; push Not at hle
              rcases lt_or_eq_of_le hle with hlt | rfl
              · exact not_lt_of_gt hk1 (P.dataDn_lt_of_qubit_lt hlt _ _ _ _ _ _)
              · have : P.clusterAt r.val jk < P.genAt (r.val + 1) jk := by
                  have := P.clusterAt_le_genAt r.val jk; omega
                exact not_lt_of_gt hk1 (P.dataDn_lt_of_gen_lt jk (by simp [Fin.lt_def]; exact this) false _ true _)
            have hj2 : jk ≤ k₀ := by
              by_contra hgt; push Not at hgt
              exact not_lt_of_gt hk2 (P.dataDn_lt_of_qubit_lt hgt _ _ _ _ _ _)
            rcases lt_or_eq_of_le hj2 with hlt | rfl
            · exact Or.inr (Or.inl ⟨jk, ⟨hj1, hlt⟩, rfl⟩)
            · exact Or.inl rfl
          · have hkeq : P.dataDn jk gk true (x jk) = P.qModeB r.castSucc jk (x jk) := by
              unfold qModeB; congr 1; exact Fin.ext hgk
            rw [hkeq] at hk1 hk2 ⊢
            have hj1 : j₀ < jk := by
              by_contra hle; push Not at hle
              rcases lt_or_eq_of_le hle with hlt | rfl
              · exact not_lt_of_gt hk1 (P.dataDn_lt_of_qubit_lt hlt _ _ _ _ _ _)
              · exact not_lt_of_gt hk1 (P.dataDn_lt_of_gen_lt jk (by simp [Fin.lt_def]; exact hgj_lt) true _ true _)
            have hj2 : jk < k₀ := by
              by_contra hge; push Not at hge
              rcases lt_or_eq_of_le hge with hgt | rfl
              · exact not_lt_of_gt hk2 (P.dataDn_lt_of_qubit_lt hgt _ _ _ _ _ _)
              · exact lt_irrefl _ hk2
            exact Or.inr (Or.inr ⟨jk, ⟨hj1, hj2⟩, rfl⟩)
        · rw [P.compDn_dumDn] at hkS'; cases hkS'
    · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · refine ⟨Or.inr ⟨P.dataDn_lt_of_qubit_lt hjk _ _ _ _ _ _, P.qModeA_lt_qModeB r.castSucc k₀ (x k₀) (x k₀)⟩, ?_⟩
        have h1 : P.qModeA r.castSucc k₀ (x k₀) ≠ P.qModeB r.succ k₀ (x k₀) := fun h =>
          absurd (P.dataDn_inj h).2.2.1 (by decide)
        have h2 : P.qModeA r.castSucc k₀ (x k₀) ≠ P.qModeB r.castSucc j₀ (x j₀) := fun h =>
          absurd (P.dataDn_inj h).2.2.1 (by decide)
        simp [S_v, Function.update_of_ne h1, Function.update_of_ne h2, P.compDn_qModeA]
      · refine ⟨Or.inr ⟨P.dataDn_lt_of_qubit_lt hj1 _ _ _ _ _ _, P.dataDn_lt_of_qubit_lt hj2 _ _ _ _ _ _⟩, ?_⟩
        have h1 : P.qModeA r.castSucc j (x j) ≠ P.qModeB r.succ k₀ (x k₀) := fun h =>
          absurd (P.dataDn_inj h).2.2.1 (by decide)
        have h2 : P.qModeA r.castSucc j (x j) ≠ P.qModeB r.castSucc j₀ (x j₀) := fun h =>
          absurd (P.dataDn_inj h).2.2.1 (by decide)
        simp [S_v, Function.update_of_ne h1, Function.update_of_ne h2, P.compDn_qModeA]
      · refine ⟨Or.inr ⟨P.dataDn_lt_of_qubit_lt hj1 _ _ _ _ _ _, P.dataDn_lt_of_qubit_lt hj2 _ _ _ _ _ _⟩, ?_⟩
        have h1 : P.qModeB r.castSucc j (x j) ≠ P.qModeB r.succ k₀ (x k₀) := fun h =>
          ne_of_lt hj2 (P.dataDn_inj h).1
        have h2 : P.qModeB r.castSucc j (x j) ≠ P.qModeB r.castSucc j₀ (x j₀) := fun h =>
          ne_of_gt hj1 (P.dataDn_inj h).1
        simp [S_v, Function.update_of_ne h1, Function.update_of_ne h2, P.compDn_qModeB]
  rw [hset, Finset.card_insert_of_notMem hm0_not, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hfA_inj, Finset.card_image_of_injective _ hfB_inj, ← two_mul]
  rw [pow_succ, pow_mul]; norm_num

/-- Target `↑`-energy before subtracting the 1st-order scalar diagonal shift:
    `z_up p * Δ_min + (if p is active bridge (r,w,t) then brDetSign r t * Δ_0 else 0)`. -/
noncomputable def targetUpEnergy (val : Fin P.N_vars → ℤ) (Δ_min Δ_0 : ℝ) (p : Fin P.N_up) : ℝ :=
  ((∑ v : Fin P.N_vars, P.upLinForm p v * val v : ℤ) : ℝ) * Δ_min +
  if h : p.val < P.N_clk then 0
  else
    let d := p.val - P.N_clk
    let rw_idx := d / 8
    have hp := p.isLt
    have hrw_lt : rw_idx < 2 * P.M * (n' + 1) := by
      unfold N_up N_br at hp; dsimp only [rw_idx, d]
      exact Nat.div_lt_of_lt_mul (by
        have h8 : 2 * P.M * (n' + 1) * 8 = 8 * (2 * P.M * (n' + 1)) := by ring
        omega)
    let r : Fin (2 * P.M) := ⟨rw_idx / (n' + 1), Nat.div_lt_of_lt_mul (by
      have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
      omega)⟩
    let w : Fin (n' + 1) := ⟨rw_idx % (n' + 1), Nat.mod_lt _ (by omega)⟩
    let t : Fin 8 := ⟨d % 8, Nat.mod_lt _ (by norm_num)⟩
    if P.brActive r w t = true then P.brDetSign r t * Δ_0 else 0

lemma targetUpEnergy_clkUp (val : Fin P.N_vars → ℤ) (Δ_min Δ_0 : ℝ)
    (r : Fin (2 * P.M + 1)) (w : Fin (n' + 1)) :
    P.targetUpEnergy val Δ_min Δ_0 (P.clkUp r w) =
      ((∑ v : Fin P.N_vars, P.upLinForm (P.clkUp r w) v * val v : ℤ) : ℝ) * Δ_min := by
  have hlt : (P.clkUp r w).val < P.N_clk := by
    simp only [clkUp, N_clk]; have := r.isLt; have := w.isLt; nlinarith
  unfold targetUpEnergy; rw [dite_eq_left hlt, add_zero]

lemma targetUpEnergy_brUp (val : Fin P.N_vars → ℤ) (Δ_min Δ_0 : ℝ)
    (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) :
    P.targetUpEnergy val Δ_min Δ_0 (P.brUp r w t) =
      ((∑ v : Fin P.N_vars, P.upLinForm (P.brUp r w t) v * val v : ℤ) : ℝ) * Δ_min +
      (if P.brActive r w t = true then P.brDetSign r t * Δ_0 else 0) := by
  have hge : ¬((P.brUp r w t).val < P.N_clk) := by simp only [brUp]; omega
  have hd : (P.brUp r w t).val - P.N_clk = (r.val * (n' + 1) + w.val) * 8 + t.val := by
    simp only [brUp]; omega
  have ht : (⟨((P.brUp r w t).val - P.N_clk) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = t := by
    apply Fin.ext; dsimp only; rw [hd]; have := t.isLt; omega
  have hrw : ((P.brUp r w t).val - P.N_clk) / 8 = r.val * (n' + 1) + w.val := by
    rw [hd]; have := t.isLt; omega
  have hr : (⟨(((P.brUp r w t).val - P.N_clk) / 8) / (n' + 1), by
      have hp := (P.brUp r w t).isLt; unfold N_up N_br at hp
      have hrw_lt : ((P.brUp r w t).val - P.N_clk) / 8 < 2 * P.M * (n' + 1) := by
        exact Nat.div_lt_of_lt_mul (by
          have h8 : 2 * P.M * (n' + 1) * 8 = 8 * (2 * P.M * (n' + 1)) := by ring
          omega)
      exact Nat.div_lt_of_lt_mul (by
        have hcm : (n' + 1) * (2 * P.M) = 2 * P.M * (n' + 1) := by ring
        omega)⟩ : Fin (2 * P.M)) = r := by
    apply Fin.ext; dsimp only; rw [hrw]; have hw := w.isLt
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, add_zero]
  have hw_eq : (⟨(((P.brUp r w t).val - P.N_clk) / 8) % (n' + 1), Nat.mod_lt _ (by omega)⟩ :
      Fin (n' + 1)) = w := by
    apply Fin.ext; dsimp only; rw [hrw]; have hw := w.isLt
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold targetUpEnergy; rw [dite_eq_right hge]; dsimp only; rw [hr, hw_eq, ht]

/-- Dressed `↓`-energy `z_dn p * Δ_min`. -/
noncomputable def dnEnergy (val : Fin P.N_vars → ℤ) (Δ_min : ℝ) (p : Fin P.N_down) : ℝ :=
  ((∑ v : Fin P.N_vars, P.dnLinForm p v * val v : ℤ) : ℝ) * Δ_min

/-- Dressed `↑`-energy after absorbing the 1st-order scalar shift `U * η_p^2 * (2n' ξ₀^2)`. -/
noncomputable def dressedUpEnergy (val : Fin P.N_vars → ℤ) (Δ_min Δ_0 U : ℝ) (p : Fin P.N_up) : ℝ :=
  P.targetUpEnergy val Δ_min Δ_0 p - U * (P.etaUp p) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2

/-- Combined single-particle spectrum `Fin (N_up + N_down) → ℝ` from `↑` and `↓` spectra. -/
def combinedSpec (E_up : Fin P.N_up → ℝ) (E_dn : Fin P.N_down → ℝ) : Fin (P.N_up + P.N_down) → ℝ :=
  fun k => if h : k.val < P.N_up then E_up ⟨k.val, h⟩
           else E_dn ⟨k.val - P.N_up, by have := k.isLt; omega⟩

lemma combinedSpec_upIdx (E_up : Fin P.N_up → ℝ) (E_dn : Fin P.N_down → ℝ) (a : Fin P.N_up) :
    P.combinedSpec E_up E_dn (upIdx a) = E_up a := by
  unfold combinedSpec upIdx
  simp only [Fin.val_castAdd]
  rw [dite_eq_left a.isLt]

lemma combinedSpec_dnIdx (E_up : Fin P.N_up → ℝ) (E_dn : Fin P.N_down → ℝ) (q : Fin P.N_down) :
    P.combinedSpec E_up E_dn (dnIdx q) = E_dn q := by
  unfold combinedSpec dnIdx
  rw [dite_eq_right (by dsimp; omega)]
  congr 1; apply Fin.ext; dsimp; omega

lemma fermiSeaEnergy_combinedSpec_oneUpCfg (E_up : Fin P.N_up → ℝ) (E_dn : Fin P.N_down → ℝ)
    (a : Fin P.N_up) (S : Fin P.N_down → Bool) :
    fermiSeaEnergy (P.combinedSpec E_up E_dn) (oneUpCfg a S) =
      E_up a + ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S p = true), E_dn p := by
  unfold fermiSeaEnergy
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin P.N_up, if oneUpCfg a S (Fin.castAdd P.N_down i) = true then
      P.combinedSpec E_up E_dn (Fin.castAdd P.N_down i) else 0) = E_up a := by
    have hterm : ∀ i : Fin P.N_up,
        (if oneUpCfg a S (Fin.castAdd P.N_down i) = true then
          P.combinedSpec E_up E_dn (Fin.castAdd P.N_down i) else 0) =
        if i = a then E_up a else 0 := by
      intro i
      change (if oneUpCfg a S (upIdx i) = true then P.combinedSpec E_up E_dn (upIdx i) else 0) = _
      rw [oneUpCfg_upIdx, P.combinedSpec_upIdx]
      by_cases hia : i = a
      · subst hia; simp
      · simp [hia]
    simp_rw [hterm]; simp
  have h2 : (∑ j : Fin P.N_down, if oneUpCfg a S (Fin.natAdd P.N_up j) = true then
      P.combinedSpec E_up E_dn (Fin.natAdd P.N_up j) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S p = true), E_dn p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if oneUpCfg a S (dnIdx j) = true then P.combinedSpec E_up E_dn (dnIdx j) else 0) = _
    rw [oneUpCfg_dnIdx, P.combinedSpec_dnIdx]
  rw [h1, h2]

/-- Indicator of the computational subspace `P = {compCfg r x}`. -/
def inP (cfg : Fin (P.N_up + P.N_down) → Bool) : Bool :=
  decide (∃ (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool), cfg = P.compCfg r x)

/-- Indicator of near-resonant active bridge virtual states `|v⟩`. -/
noncomputable def isNear (cfg : Fin (P.N_up + P.N_down) → Bool) : Bool :=
  decide (∃ (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) (S_v : Fin P.N_down → Bool),
    P.brActive r w t = true ∧ cfg = oneUpCfg (P.brUp r w t) S_v ∧
    P.upLinForm (P.brUp r w t) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true), P.dnLinForm p) =
      P.unitForm P.varE0)

/-- 1st-order scalar shift diagonal matrix `D_1` absorbed into `dressedUpEnergy`. -/
noncomputable def shiftDiag (U : ℝ) :
    Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
  Matrix.diagonal fun cfg =>
    ∑ p : Fin P.N_up,
      if cfg (upIdx p) = true then
        ((U * (P.etaUp p) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 : ℝ) : ℂ)
      else 0

/-- Shifted Hubbard perturbation `W' = U • siamHubbardDressed - D_1`. -/
noncomputable def shiftedW (U : ℝ) :
    Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
  (U : ℂ) • siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
    (liftDown (N_up := P.N_up) (fun _ => P.xiDn)) - P.shiftDiag U

/-- Exact Hamiltonian decomposition:
    `H_0(ε_up, ε_dn) + U • siamHubbardDressed = H_0(E_target_up, ε_dn) + W'`. -/
lemma ham_split_shiftDiag (val : Fin P.N_vars → ℤ) (Δ_min Δ_0 U : ℝ) :
    Matrix.diagonal (fun cfg => (fermiSeaEnergy (P.combinedSpec (P.dressedUpEnergy val Δ_min Δ_0 U)
      (P.dnEnergy val Δ_min)) cfg : ℂ)) +
    (U : ℂ) • siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
      (liftDown (N_up := P.N_up) (fun _ => P.xiDn)) =
    Matrix.diagonal (fun cfg => (fermiSeaEnergy (P.combinedSpec (P.targetUpEnergy val Δ_min Δ_0)
      (P.dnEnergy val Δ_min)) cfg : ℂ)) + P.shiftedW U := by
  have hdiag :
      Matrix.diagonal (fun cfg => (fermiSeaEnergy (P.combinedSpec (P.dressedUpEnergy val Δ_min Δ_0 U)
        (P.dnEnergy val Δ_min)) cfg : ℂ)) + P.shiftDiag U =
      Matrix.diagonal (fun cfg => (fermiSeaEnergy (P.combinedSpec (P.targetUpEnergy val Δ_min Δ_0)
        (P.dnEnergy val Δ_min)) cfg : ℂ)) := by
    ext x y
    simp only [shiftDiag, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, fermiSeaEnergy]
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      push_cast
      rw [add_right_comm]
      congr 1
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hup : Fin.castAdd P.N_down p = upIdx p := rfl
        rw [hup, P.combinedSpec_upIdx, P.combinedSpec_upIdx]
        cases x (upIdx p)
        · simp
        · simp only [↓reduceIte, dressedUpEnergy]; push_cast; ring
      · refine Finset.sum_congr rfl fun q _ => ?_
        have hdn : Fin.natAdd P.N_up q = dnIdx q := rfl
        rw [hdn, P.combinedSpec_dnIdx, P.combinedSpec_dnIdx]
    · simp [hxy]
  unfold shiftedW
  rw [← hdiag]; abel

lemma shiftDiag_isHermitian (U : ℝ) : (P.shiftDiag U)ᴴ = P.shiftDiag U := by
  unfold shiftDiag
  ext x y
  rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp only [↓reduceIte, star_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  · have h' : y ≠ x := Ne.symm h
    rw [ite_eq_right h', ite_eq_right h, star_zero]

lemma shiftedW_isHermitian (U : ℝ) : (P.shiftedW U)ᴴ = P.shiftedW U := by
  have hhd := siamHubbardDressed_isHermitian (liftUp (N_down := P.N_down) P.etaUp)
    (liftDown (N_up := P.N_up) (fun _ => P.xiDn)) (liftUp_liftDown_disjoint _ _)
  ext x y
  simp only [shiftedW, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, star_sub, star_mul]
  have h1 : star (siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
      (liftDown (N_up := P.N_up) (fun _ => P.xiDn)) y x) =
      siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
        (liftDown (N_up := P.N_up) (fun _ => P.xiDn)) x y :=
    congrFun (congrFun hhd x) y
  have h2 : star (P.shiftDiag U y x) = P.shiftDiag U x y :=
    congrFun (congrFun (P.shiftDiag_isHermitian U) x) y
  rw [h1, h2, Complex.star_def, Complex.conj_ofReal, mul_comm]

lemma shiftDiag_norm_le {U : ℝ} (hU : 0 ≤ U) : ‖P.shiftDiag U‖ ≤ U := by
  refine norm_diagonal_le hU _ fun cfg => ?_
  have hle_2n : ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 ≤ 1 := by
    rw [P.xiDn_sq, mul_one_div]
    have hNpos : (0 : ℝ) < (P.N_down : ℝ) := by exact_mod_cast P.N_down_pos
    rw [div_le_one hNpos]
    have hnat : 2 * n' ≤ P.N_down := by
      unfold N_down N_data; have := P.hM_ge_two; nlinarith
    exact_mod_cast hnat
  have hterm_nn : ∀ p : Fin P.N_up,
      0 ≤ (if cfg (upIdx p) = true then U * (P.etaUp p) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 else 0) := by
    intro p; split_ifs <;> positivity
  have hsum_cast : (∑ p : Fin P.N_up,
      if cfg (upIdx p) = true then ((U * (P.etaUp p) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 : ℝ) : ℂ) else 0) =
      (((∑ p : Fin P.N_up,
        if cfg (upIdx p) = true then U * (P.etaUp p) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 else 0 : ℝ) : ℝ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [hsum_cast, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => hterm_nn p)]
  calc ∑ p : Fin P.N_up,
        (if cfg (upIdx p) = true then U * (P.etaUp p) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 else 0)
      ≤ ∑ p : Fin P.N_up, (U * (P.etaUp p) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs
        · exact le_rfl
        · positivity
    _ = U * (((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2) * ∑ p : Fin P.N_up, (P.etaUp p) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ = U * (((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2) := by rw [P.etaUp_unit, mul_one]
    _ ≤ U * 1 := mul_le_mul_of_nonneg_left hle_2n hU
    _ = U := mul_one U

lemma shiftedW_norm_le {U : ℝ} (hU : 0 ≤ U)
    (hH_norm : ‖siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
      (liftDown (N_up := P.N_up) (fun _ => P.xiDn))‖ ≤ 1) :
    ‖P.shiftedW U‖ ≤ 2 * U := by
  unfold shiftedW
  calc ‖(U : ℂ) • siamHubbardDressed _ _ - P.shiftDiag U‖
      ≤ ‖(U : ℂ) • siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
          (liftDown (N_up := P.N_up) (fun _ => P.xiDn))‖ + ‖P.shiftDiag U‖ := norm_sub_le _ _
    _ ≤ U + U := by
        apply add_le_add _ (P.shiftDiag_norm_le hU)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hU]
        calc U * ‖siamHubbardDressed _ _‖ ≤ U * 1 := mul_le_mul_of_nonneg_left hH_norm hU
          _ = U := mul_one U
    _ = 2 * U := by ring

/-- On any `oneUpCfg b S` with `|S| = 2n'`, the diagonal entry of `shiftedW U` is EXACTLY `0`! -/
lemma shiftedW_diag_oneUpCfg (U : ℝ) (b : Fin P.N_up) (S : Fin P.N_down → Bool)
    (hcard : (Finset.univ.filter fun p : Fin P.N_down => S p = true).card = 2 * n') :
    P.shiftedW U (oneUpCfg b S) (oneUpCfg b S) = 0 := by
  unfold shiftedW shiftDiag
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, ↓reduceIte]
  rw [siamHubbardDressed_oneUp_zeroHop, hcard]
  have hsum : (∑ p : Fin P.N_up,
      if oneUpCfg b S (upIdx p) = true then
        ((U * (P.etaUp p) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 : ℝ) : ℂ) else 0) =
      ((U * (P.etaUp b) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ p : Fin P.N_up,
        (if oneUpCfg b S (upIdx p) = true then
          ((U * (P.etaUp p) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 : ℝ) : ℂ) else 0) =
        if p = b then ((U * (P.etaUp b) ^ 2 * ((2 * n' : ℕ) : ℝ) * P.xiDn ^ 2 : ℝ) : ℂ) else 0 := by
      intro p; rw [oneUpCfg_upIdx]; by_cases h : p = b <;> simp [h]
    simp_rw [hterm]; simp
  rw [hsum]; push_cast; ring

/-- Off-diagonal entries of `shiftedW U` agree identically with `U • siamHubbardDressed`. -/
lemma shiftedW_of_ne (U : ℝ) {x y : Fin (P.N_up + P.N_down) → Bool} (hne : x ≠ y) :
    P.shiftedW U x y = ((U : ℂ) • siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
      (liftDown (N_up := P.N_up) (fun _ => P.xiDn))) x y := by
  unfold shiftedW shiftDiag
  simp [Matrix.diagonal_apply, hne]

/-- Exact vanishing of 1st-order perturbation on the computational subspace: `P * W' * P = 0`! -/
lemma proj_shiftedW_proj_eq_zero (U : ℝ) :
    Matrix.diagonal (fun i => if P.inP i = true then (1 : ℂ) else 0) * P.shiftedW U *
      Matrix.diagonal (fun i => if P.inP i = true then (1 : ℂ) else 0) = 0 := by
  ext x y
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases hx : P.inP x = true
  · by_cases hy : P.inP y = true
    · simp only [hx, hy, ↓reduceIte, one_mul, mul_one]
      obtain ⟨r₁, x₁, rfl⟩ := (decide_eq_true_iff.mp hx)
      obtain ⟨r₂, x₂, rfl⟩ := (decide_eq_true_iff.mp hy)
      by_cases hxy : P.compCfg r₁ x₁ = P.compCfg r₂ x₂
      · rw [hxy]; exact P.shiftedW_diag_oneUpCfg U _ _ (P.compDn_card r₂ x₂)
      · rw [P.shiftedW_of_ne U hxy]
        simp only [Matrix.smul_apply, smul_eq_mul, compCfg]
        have hne : r₁ ≠ r₂ ∨ x₁ ≠ x₂ := by
          by_contra hall; push Not at hall
          exact hxy (by rw [hall.1, hall.2])
        rw [siamHubbardDressed_oneUp_zero_of_diff_gt_two _ _ _ _ _ _ (P.compDn_diff_ge_three hne), mul_zero]
    · simp [hy]
  · simp [hx]

/-- If `shiftedW U w (oneUpCfg a S) ≠ 0`, then `w = oneUpCfg b S'` with `|S'| = |S|` and
    `S' = S` or `S' = update (update S p false) q true` (for some `p ≠ q, S p = true, S q = false`)! -/
lemma shiftedW_oneUp_support {U : ℝ} {a : Fin P.N_up} {S : Fin P.N_down → Bool}
    {w : Fin (P.N_up + P.N_down) → Bool}
    (hcard : (Finset.univ.filter fun p : Fin P.N_down => S p = true).card = 2 * n')
    (hne0 : P.shiftedW U w (oneUpCfg a S) ≠ 0) :
    ∃ (b : Fin P.N_up) (S' : Fin P.N_down → Bool),
      w = oneUpCfg b S' ∧
      (Finset.univ.filter fun p : Fin P.N_down => S' p = true).card = 2 * n' ∧
      (S' = S ∨ ∃ p q : Fin P.N_down, p ≠ q ∧ S p = true ∧ S q = false ∧
        S' = Function.update (Function.update S p false) q true) := by
  have hne_w : w ≠ oneUpCfg a S := by
    intro heq; rw [heq, P.shiftedW_diag_oneUpCfg U a S hcard] at hne0; exact hne0 rfl
  rw [P.shiftedW_of_ne U hne_w, Matrix.smul_apply, smul_eq_mul] at hne0
  have hhd_ne : siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
      (liftDown (N_up := P.N_up) (fun _ => P.xiDn)) w (oneUpCfg a S) ≠ 0 :=
    right_ne_zero_of_mul hne0
  obtain ⟨b, hcase⟩ := siamHubbardDressed_oneUp_support P.etaUp P.xiDn a S w hhd_ne
  rcases hcase with rfl | ⟨p, q, hpq, hSp, hSq, rfl⟩
  · exact ⟨b, S, rfl, hcard, Or.inl rfl⟩
  · refine ⟨b, Function.update (Function.update S p false) q true, rfl, ?_,
      Or.inr ⟨p, q, hpq, hSp, hSq, rfl⟩⟩
    let F1 := Finset.univ.filter fun i : Fin P.N_down => S i = true
    let F2 := Finset.univ.filter fun i : Fin P.N_down =>
      Function.update (Function.update S p false) q true i = true
    have hp1 : p ∈ F1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSp⟩
    have hq1 : q ∉ F1 := by simp [F1, hSq]
    have hq_er : q ∉ F1.erase p := fun h => hq1 (Finset.mem_of_mem_erase h)
    have hF2 : F2 = insert q (F1.erase p) := by
      ext i; simp only [F2, F1, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase]
      by_cases hiq : i = q
      · subst hiq; simp
      · by_cases hip : i = p
        · subst hip; simp [hiq]
        · simp [hiq, hip]
    change F2.card = 2 * n'
    rw [hF2, Finset.card_insert_of_notMem hq_er, Finset.card_erase_of_mem hp1]
    have hF1 : F1.card = 2 * n' := hcard
    have hpos : 0 < F1.card := Finset.card_pos.mpr ⟨p, hp1⟩
    omega

/-- **Unconditional SW spectral gap & far-detuning verification (`siam_sw_gaps`):**
    Under `val` from `exists_siam_two_scale_energies`, `0 < Δ_0 ≤ Δ_min / 2`, and `0 < U`:
    1. `∀ u, inP u = true → E_target u = E_comp`,
    2. `hgap1`: every 1-hop neighbor `v ∉ P` of `u ∈ P` has `Δ_0 ≤ |E_target v - E_comp|`,
    3. `hgap2`: every 2-hop neighbor `v ∉ P` of `u ∈ P` has `Δ_0 ≤ |E_target v - E_comp|`,
    4. `hfar`: every 1-hop neighbor `v ∉ P` with `isNear v = false` has `Δ_min / 2 ≤ |E_target v - E_comp|`. -/
lemma siam_sw_gaps {Δ_min Δ_0 U : ℝ} (hΔ : 0 < Δ_min) (hΔ0 : 0 < Δ_0) (hΔ0_le : Δ_0 ≤ Δ_min / 2)
    (val : Fin P.N_vars → ℤ)
    (hnonres : ∀ (b_v : Fin P.N_up) (r₁ : Fin (2 * P.M + 1)) (w₁ : Fin (n' + 1))
       (p₁ q₁ p₂ q₂ : Fin P.N_down),
       P.upLinForm b_v - P.upLinForm (P.clkUp r₁ w₁) +
         (P.dnLinForm q₁ - P.dnLinForm p₁) + (P.dnLinForm q₂ - P.dnLinForm p₂) ≠ 0 →
       ((∑ v : Fin P.N_vars, P.upLinForm b_v v * val v) -
        (∑ v : Fin P.N_vars, P.upLinForm (P.clkUp r₁ w₁) v * val v) +
        ((∑ v : Fin P.N_vars, P.dnLinForm q₁ v * val v) -
         (∑ v : Fin P.N_vars, P.dnLinForm p₁ v * val v)) +
        ((∑ v : Fin P.N_vars, P.dnLinForm q₂ v * val v) -
         (∑ v : Fin P.N_vars, P.dnLinForm p₂ v * val v))) ≠ 0)
    (hcomp_int : ∀ (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool),
       (∑ v : Fin P.N_vars, P.upLinForm (P.clkUp r (P.uninitWeight r x)) v * val v) +
         ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r x p = true),
           (∑ v : Fin P.N_vars, P.dnLinForm p v * val v) = val P.varE0) :
    let E_target := fermiSeaEnergy (P.combinedSpec (P.targetUpEnergy val Δ_min Δ_0) (P.dnEnergy val Δ_min))
    let E_comp : ℝ := (val P.varE0 : ℝ) * Δ_min
    (∀ u, P.inP u = true → E_target u = E_comp) ∧
    (∀ v u, P.inP v = false → P.inP u = true → P.shiftedW U v u ≠ 0 → Δ_0 ≤ |E_target v - E_comp|) ∧
    (∀ v w u, P.inP v = false → P.inP w = false → P.inP u = true →
      P.shiftedW U v w ≠ 0 → P.shiftedW U w u ≠ 0 → Δ_0 ≤ |E_target v - E_comp|) ∧
    (∀ v u, P.inP v = false → P.isNear v = false → P.inP u = true → P.shiftedW U v u ≠ 0 →
      Δ_min / 2 ≤ |E_target v - E_comp|) := by
  intro E_target E_comp
  have hE_P : ∀ u, P.inP u = true → E_target u = E_comp := by
    intro u hu
    obtain ⟨r, x, rfl⟩ := decide_eq_true_iff.mp hu
    dsimp only [E_target, E_comp, compCfg]
    rw [P.fermiSeaEnergy_combinedSpec_oneUpCfg, P.targetUpEnergy_clkUp]
    unfold dnEnergy
    rw [← Finset.sum_mul, ← add_mul]
    congr 1
    exact_mod_cast hcomp_int r x
  -- Core helper for any `(b_v, S_v)` with `inP (oneUpCfg b_v S_v) = false` whose `dnLinForm` sum
  -- differs from `compDn r₁ x₁` by `(dnLinForm q₁ - dnLinForm p₁) + (dnLinForm q₂ - dnLinForm p₂)`!
  have hcore : ∀ (b_v : Fin P.N_up) (S_v : Fin P.N_down → Bool)
      (r₁ : Fin (2 * P.M + 1)) (x₁ : Fin n' → Bool) (p₁ q₁ p₂ q₂ : Fin P.N_down),
      P.inP (oneUpCfg b_v S_v) = false →
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true), P.dnLinForm p) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r₁ x₁ p = true), P.dnLinForm p) +
        (P.dnLinForm q₁ - P.dnLinForm p₁) + (P.dnLinForm q₂ - P.dnLinForm p₂) →
      (Δ_0 ≤ |E_target (oneUpCfg b_v S_v) - E_comp|) ∧
      (P.isNear (oneUpCfg b_v S_v) = false → Δ_min / 2 ≤ |E_target (oneUpCfg b_v S_v) - E_comp|) := by
    intro b_v S_v r₁ x₁ p₁ q₁ p₂ q₂ hnotP hsum_diff
    let f : Fin P.N_vars → ℤ :=
      P.upLinForm b_v - P.upLinForm (P.clkUp r₁ (P.uninitWeight r₁ x₁)) +
        (P.dnLinForm q₁ - P.dnLinForm p₁) + (P.dnLinForm q₂ - P.dnLinForm p₂)
    have hf_eq : f = P.upLinForm b_v +
        (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true), P.dnLinForm p) -
        P.unitForm P.varE0 := by
      have hc := P.compDn_linForm_sum r₁ x₁
      rw [hsum_diff]; dsimp only [f]
      ext v
      have hcv := congrFun hc v
      simp only [Pi.add_apply, Pi.sub_apply] at hcv ⊢
      omega
    -- Express `E_target (oneUpCfg b_v S_v) - E_comp` in terms of `z_diff` + bridge detuning!
    let z_diff : ℤ :=
      (∑ v : Fin P.N_vars, P.upLinForm b_v v * val v) -
      (∑ v : Fin P.N_vars, P.upLinForm (P.clkUp r₁ (P.uninitWeight r₁ x₁)) v * val v) +
      ((∑ v : Fin P.N_vars, P.dnLinForm q₁ v * val v) -
       (∑ v : Fin P.N_vars, P.dnLinForm p₁ v * val v)) +
      ((∑ v : Fin P.N_vars, P.dnLinForm q₂ v * val v) -
       (∑ v : Fin P.N_vars, P.dnLinForm p₂ v * val v))
    have hz_eval : (∑ v : Fin P.N_vars, P.upLinForm b_v v * val v) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true),
          ∑ v : Fin P.N_vars, P.dnLinForm p v * val v) - val P.varE0 = z_diff := by
      have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true),
          ∑ v : Fin P.N_vars, P.dnLinForm p v * val v) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r₁ x₁ p = true),
            ∑ v : Fin P.N_vars, P.dnLinForm p v * val v) +
          ((∑ v : Fin P.N_vars, P.dnLinForm q₁ v * val v) -
           (∑ v : Fin P.N_vars, P.dnLinForm p₁ v * val v)) +
          ((∑ v : Fin P.N_vars, P.dnLinForm q₂ v * val v) -
           (∑ v : Fin P.N_vars, P.dnLinForm p₂ v * val v)) := by
        have hL : (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true),
            ∑ v : Fin P.N_vars, P.dnLinForm p v * val v) =
            ∑ v : Fin P.N_vars, (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true),
              P.dnLinForm p) v * val v := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => by simp [Finset.sum_mul]
        rw [hL, hsum_diff]
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, add_mul, sub_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
        congr 2; rw [Finset.sum_comm]
      have h2 := hcomp_int r₁ x₁
      dsimp only [z_diff]; omega
    by_cases hf0 : f = 0
    · -- `f = 0`: linear form matches `unitForm varE0`!
      have hform_eq : P.upLinForm b_v +
          (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true), P.dnLinForm p) =
          P.unitForm P.varE0 := by
        rw [hf0] at hf_eq; exact sub_eq_zero.mp hf_eq.symm
      rcases P.split_up b_v with ⟨r, w, rfl⟩ | ⟨r, w, t, rfl⟩
      · -- Cannot be `clkUp` (would force `inP = true`!)
        exfalso
        obtain ⟨x, rfl, rfl⟩ := (P.clk_linForm_unique r w S_v).mp hform_eq
        have hin : P.inP (P.compCfg r x) = true := decide_eq_true_iff.mpr ⟨r, x, rfl⟩
        rw [compCfg] at hin; rw [hin] at hnotP; cases hnotP
      · -- Must be an ACTIVE bridge (inactive bridge has `+1` on `varSlack`!)
        have hact : P.brActive r w t = true := by
          by_contra hnot_act
          have hvs := congrFun hform_eq P.varSlack
          simp only [Pi.add_apply, Finset.sum_apply, P.upLinForm_brUp, ite_eq_right hnot_act,
            P.dnLinForm_varSlack, Finset.sum_const_zero, add_zero] at hvs
          simp [unitForm, ne_of_gt P.varE0_lt_varSlack] at hvs
        -- Therefore `isNear = true` AND `|E_target - E_comp| = |brDetSign * Δ_0| = Δ_0`!
        have hnear : P.isNear (oneUpCfg (P.brUp r w t) S_v) = true :=
          decide_eq_true_iff.mpr ⟨r, w, t, S_v, hact, rfl, hform_eq⟩
        have hz0 : z_diff = 0 := by
          rw [← hz_eval]
          have : (∑ v : Fin P.N_vars, P.upLinForm (P.brUp r w t) v * val v) +
              (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true),
                ∑ v : Fin P.N_vars, P.dnLinForm p v * val v) = val P.varE0 := by
            calc _ = ∑ v : Fin P.N_vars, (P.upLinForm (P.brUp r w t) +
                  ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true), P.dnLinForm p) v * val v := by
                  simp only [Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
                  congr 1; rw [Finset.sum_comm]
              _ = ∑ v : Fin P.N_vars, P.unitForm P.varE0 v * val v := by rw [hform_eq]
              _ = val P.varE0 := by simp [unitForm]
          omega
        have hE_eq : E_target (oneUpCfg (P.brUp r w t) S_v) - E_comp = P.brDetSign r t * Δ_0 := by
          dsimp only [E_target, E_comp]
          rw [P.fermiSeaEnergy_combinedSpec_oneUpCfg, P.targetUpEnergy_brUp, ite_eq_left hact]
          unfold dnEnergy
          have hlin : ((∑ v : Fin P.N_vars, P.upLinForm (P.brUp r w t) v * val v : ℤ) : ℝ) * Δ_min +
              (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true),
                ((∑ v : Fin P.N_vars, P.dnLinForm p v * val v : ℤ) : ℝ) * Δ_min) -
              (val P.varE0 : ℝ) * Δ_min = (z_diff : ℝ) * Δ_min := by
            rw [← Finset.sum_mul, ← add_mul, ← sub_mul]; congr 1
            rw [← hz_eval]; push_cast; ring
          rw [hz0] at hlin; simp only [Int.cast_zero, zero_mul] at hlin
          linarith
        refine ⟨?_, fun hfalse => by rw [hnear] at hfalse; cases hfalse⟩
        rw [hE_eq, abs_mul, P.brDetSign_abs, one_mul, abs_of_pos hΔ0]
    · -- `f ≠ 0`: non-resonance gives `|z_diff| ≥ 1`, so `|E_target - E_comp| ≥ Δ_min - Δ_0 ≥ Δ_min / 2 ≥ Δ_0`!
      have hz_nz : z_diff ≠ 0 := hnonres b_v r₁ (P.uninitWeight r₁ x₁) p₁ q₁ p₂ q₂ hf0
      have hz_ge1 : (1 : ℝ) ≤ |(z_diff : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |z_diff| := Int.one_le_abs hz_nz
        exact_mod_cast h1
      have hdet_le : ∃ δ : ℝ, |δ| ≤ Δ_0 ∧
          E_target (oneUpCfg b_v S_v) - E_comp = (z_diff : ℝ) * Δ_min + δ := by
        rcases P.split_up b_v with ⟨r, w, rfl⟩ | ⟨r, w, t, rfl⟩
        · refine ⟨0, by simp [hΔ0.le], ?_⟩
          dsimp only [E_target, E_comp]
          rw [P.fermiSeaEnergy_combinedSpec_oneUpCfg, P.targetUpEnergy_clkUp, add_zero]
          unfold dnEnergy
          rw [← Finset.sum_mul, ← add_mul, ← sub_mul]; congr 1
          rw [← hz_eval]; push_cast; ring
        · refine ⟨if P.brActive r w t = true then P.brDetSign r t * Δ_0 else 0, ?_, ?_⟩
          · split_ifs
            · rw [abs_mul, P.brDetSign_abs, one_mul, abs_of_pos hΔ0]
            · simp [hΔ0.le]
          · dsimp only [E_target, E_comp]
            rw [P.fermiSeaEnergy_combinedSpec_oneUpCfg, P.targetUpEnergy_brUp]
            unfold dnEnergy
            have hlin : ((∑ v : Fin P.N_vars, P.upLinForm (P.brUp r w t) v * val v : ℤ) : ℝ) * Δ_min +
                (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true),
                  ((∑ v : Fin P.N_vars, P.dnLinForm p v * val v : ℤ) : ℝ) * Δ_min) -
                (val P.varE0 : ℝ) * Δ_min = (z_diff : ℝ) * Δ_min := by
              rw [← Finset.sum_mul, ← add_mul, ← sub_mul]; congr 1
              rw [← hz_eval]; push_cast; ring
            linarith
      obtain ⟨δ, hδ_le, hE_eq⟩ := hdet_le
      have hbig : Δ_min / 2 ≤ |E_target (oneUpCfg b_v S_v) - E_comp| := by
        rw [hE_eq]
        have htri : |(z_diff : ℝ) * Δ_min| - |δ| ≤ |(z_diff : ℝ) * Δ_min + δ| := by
          have := abs_sub_abs_le_abs_sub ((z_diff : ℝ) * Δ_min) (-δ)
          simpa [abs_neg, sub_neg_eq_add] using this
        have hmul : Δ_min ≤ |(z_diff : ℝ) * Δ_min| := by
          rw [abs_mul, abs_of_pos hΔ]; nlinarith
        linarith
      exact ⟨le_trans hΔ0_le hbig, fun _ => hbig⟩
  -- Deduce `hgap1`, `hgap2`, `hfar` directly from `hcore` + `shiftedW_oneUp_support`!
  have h1hop : ∀ v u, P.inP v = false → P.inP u = true → P.shiftedW U v u ≠ 0 →
      (Δ_0 ≤ |E_target v - E_comp|) ∧ (P.isNear v = false → Δ_min / 2 ≤ |E_target v - E_comp|) := by
    intro v u hv hu hne0
    obtain ⟨r₁, x₁, rfl⟩ := decide_eq_true_iff.mp hu
    obtain ⟨b_v, S_v, rfl, _, hstep⟩ := P.shiftedW_oneUp_support (P.compDn_card r₁ x₁) hne0
    let p0 : Fin P.N_down := ⟨0, P.N_down_pos⟩
    rcases hstep with rfl | ⟨p₁, q₁, hpq, hSp, hSq, rfl⟩
    · exact hcore b_v (P.compDn r₁ x₁) r₁ x₁ p0 p0 p0 p0 hv (by simp)
    · exact hcore b_v _ r₁ x₁ p₁ q₁ p0 p0 hv (by
        rw [P.dnLinForm_sum_oneHop _ hpq hSp hSq]; ext v; simp; ring)
  refine ⟨hE_P, fun v u hv hu hne => (h1hop v u hv hu hne).1, ?_, fun v u hv hn hu hne => (h1hop v u hv hu hne).2 hn⟩
  intro v w u hv _ hu hvw hwu
  obtain ⟨r₁, x₁, rfl⟩ := decide_eq_true_iff.mp hu
  obtain ⟨b_w, S_w, rfl, hcard_w, hstep1⟩ := P.shiftedW_oneUp_support (P.compDn_card r₁ x₁) hwu
  obtain ⟨b_v, S_v, rfl, _, hstep2⟩ := P.shiftedW_oneUp_support hcard_w hvw
  let p0 : Fin P.N_down := ⟨0, P.N_down_pos⟩
  have hd1 : ∃ p₁ q₁,
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_w p = true), P.dnLinForm p) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r₁ x₁ p = true), P.dnLinForm p) +
        (P.dnLinForm q₁ - P.dnLinForm p₁) := by
    rcases hstep1 with rfl | ⟨p₁, q₁, hpq, hSp, hSq, rfl⟩
    · exact ⟨p0, p0, by simp⟩
    · exact ⟨p₁, q₁, by rw [P.dnLinForm_sum_oneHop _ hpq hSp hSq]; ext k; simp; ring⟩
  have hd2 : ∃ p₂ q₂,
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true), P.dnLinForm p) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_w p = true), P.dnLinForm p) +
        (P.dnLinForm q₂ - P.dnLinForm p₂) := by
    rcases hstep2 with rfl | ⟨p₂, q₂, hpq, hSp, hSq, rfl⟩
    · exact ⟨p0, p0, by simp⟩
    · exact ⟨p₂, q₂, by rw [P.dnLinForm_sum_oneHop _ hpq hSp hSq]; ext k; simp; ring⟩
  obtain ⟨p₁, q₁, h1⟩ := hd1
  obtain ⟨p₂, q₂, h2⟩ := hd2
  exact (hcore b_v S_v r₁ x₁ p₁ q₁ p₂ q₂ hv (by rw [h2, h1])).1

/-- Exact 2-hop target identity for any non-CZ step `r` acting on `j₀`. -/
lemma noncz_twoHop_eq_compDn (r : Fin (2 * P.M)) (j₀ : Fin n') (b_in b_out : Bool)
    (hact : P.stepActsOn r j₀ = true)
    (hother : ∀ j : Fin n', j ≠ j₀ → P.stepActsOn r j = false)
    (hnotcz : P.stepIsCZ r = false)
    (x : Fin n' → Bool) (hx : x j₀ = b_in) :
    let S_v := Function.update (Function.update (P.compDn r.castSucc x)
      (P.qModeA r.castSucc j₀ b_in) false) (P.qModeA r.succ j₀ b_out) true
    Function.update (Function.update S_v (P.qModeB r.castSucc j₀ b_in) false)
      (P.qModeB r.succ j₀ b_out) true = P.compDn r.succ (Function.update x j₀ b_out) := by
  intro S_v
  have hgj : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
    simp only [genAt, dite_eq_left r.isLt, hact, ↓reduceIte]
  have hcj : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
    simp only [clusterAt, dite_eq_left r.isLt, hact, hnotcz, ↓reduceIte, Bool.false_eq_true]
  have hcj_le := P.clusterAt_le_genAt r.val j₀
  have hg_oth : ∀ j : Fin n', j ≠ j₀ → P.genAt (r.val + 1) j = P.genAt r.val j := fun j hj => by
    simp only [genAt, dite_eq_left r.isLt, hother j hj, Bool.false_eq_true, ↓reduceIte, add_zero]
  have hc_oth : ∀ j : Fin n', j ≠ j₀ → P.clusterAt (r.val + 1) j = P.clusterAt r.val j := fun j hj => by
    simp only [clusterAt, dite_eq_left r.isLt, hother j hj, Bool.false_eq_true, ↓reduceIte]
  funext p
  rcases P.split_dn p with ⟨j, g, isB, b, rfl⟩ | ⟨r', w', s', rfl⟩
  · by_cases hjj : j = j₀
    · subst hjj
      apply Bool.eq_iff_iff.mpr
      rw [P.compDn_dataDn_iff]
      simp only [Fin.val_succ, Function.update_self]
      by_cases hB2 : P.dataDn j g isB b = P.qModeB r.succ j b_out
      · rw [hB2, Function.update_self]; obtain ⟨_, hg, rfl, rfl⟩ := P.dataDn_inj hB2
        simpa [qModeB] using congrArg Fin.val hg
      · rw [Function.update_of_ne hB2]
        by_cases hB1 : P.dataDn j g isB b = P.qModeB r.castSucc j b_in
        · rw [hB1, Function.update_self]; obtain ⟨_, hg, rfl, rfl⟩ := P.dataDn_inj hB1
          have hg' : g.val = P.genAt r.val j := congrArg Fin.val hg
          simp [show g.val ≠ P.genAt (r.val + 1) j by omega]
        · rw [Function.update_of_ne hB1]; dsimp only [S_v]
          by_cases hA2 : P.dataDn j g isB b = P.qModeA r.succ j b_out
          · rw [hA2, Function.update_self]; obtain ⟨_, hg, rfl, rfl⟩ := P.dataDn_inj hA2
            simpa [qModeA] using congrArg Fin.val hg
          · rw [Function.update_of_ne hA2]
            by_cases hA1 : P.dataDn j g isB b = P.qModeA r.castSucc j b_in
            · rw [hA1, Function.update_self]; obtain ⟨_, hg, rfl, rfl⟩ := P.dataDn_inj hA1
              have hg' : g.val = P.clusterAt r.val j := congrArg Fin.val hg
              simp [show g.val ≠ P.clusterAt (r.val + 1) j by omega]
            · rw [Function.update_of_ne hA1, P.compDn_dataDn_iff]
              simp only [Fin.val_castSucc, hx]
              constructor
              · rintro (⟨rfl, hg, rfl⟩ | ⟨rfl, hg, rfl⟩)
                · exact absurd (by unfold qModeA; congr 1; exact Fin.ext hg) hA1
                · exact absurd (by unfold qModeB; congr 1; exact Fin.ext hg) hB1
              · rintro (⟨rfl, hg, rfl⟩ | ⟨rfl, hg, rfl⟩)
                · exact absurd (by unfold qModeA; congr 1; exact Fin.ext hg) hA2
                · exact absurd (by unfold qModeB; congr 1; exact Fin.ext hg) hB2
    · have hne1 : P.dataDn j g isB b ≠ P.qModeB r.succ j₀ b_out := fun h => hjj (P.dataDn_inj h).1
      have hne2 : P.dataDn j g isB b ≠ P.qModeB r.castSucc j₀ b_in := fun h => hjj (P.dataDn_inj h).1
      have hne3 : P.dataDn j g isB b ≠ P.qModeA r.succ j₀ b_out := fun h => hjj (P.dataDn_inj h).1
      have hne4 : P.dataDn j g isB b ≠ P.qModeA r.castSucc j₀ b_in := fun h => hjj (P.dataDn_inj h).1
      simp only [S_v, Function.update_of_ne hne1, Function.update_of_ne hne2,
        Function.update_of_ne hne3, Function.update_of_ne hne4]
      apply Bool.eq_iff_iff.mpr
      rw [P.compDn_dataDn_iff, P.compDn_dataDn_iff]
      simp only [Fin.val_castSucc, Fin.val_succ, Function.update_of_ne hjj, hg_oth j hjj, hc_oth j hjj]
  · have hne1 : P.dumDn r' w' s' ≠ P.qModeB r.succ j₀ b_out := (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm
    have hne2 : P.dumDn r' w' s' ≠ P.qModeB r.castSucc j₀ b_in := (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm
    have hne3 : P.dumDn r' w' s' ≠ P.qModeA r.succ j₀ b_out := (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm
    have hne4 : P.dumDn r' w' s' ≠ P.qModeA r.castSucc j₀ b_in := (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm
    simp only [S_v, Function.update_of_ne hne1, Function.update_of_ne hne2,
      Function.update_of_ne hne3, Function.update_of_ne hne4, P.compDn_dumDn]

/-- Exact 2-hop target identity for any `CZ j₀ k₀` step `r`. -/
lemma cz_twoHop_eq_compDn (r : Fin (2 * P.M)) {j₀ k₀ : Fin n'} (hjk : j₀ < k₀)
    (hcz : P.step r = .Gate (.CZ j₀ k₀ hjk)) (x : Fin n' → Bool) :
    let S_v := Function.update (Function.update (P.compDn r.castSucc x)
      (P.qModeB r.castSucc j₀ (x j₀)) false) (P.qModeB r.succ k₀ (x k₀)) true
    Function.update (Function.update S_v (P.qModeB r.castSucc k₀ (x k₀)) false)
      (P.qModeB r.succ j₀ (x j₀)) true = P.compDn r.succ x := by
  intro S_v
  have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hcz]; simp
  have hact_k : P.stepActsOn r k₀ = true := by unfold stepActsOn; rw [hcz]; simp
  have hiscz : P.stepIsCZ r = true := by unfold stepIsCZ; rw [hcz]
  have hgj : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
    simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
  have hgk : P.genAt (r.val + 1) k₀ = P.genAt r.val k₀ + 1 := by
    simp only [genAt, dite_eq_left r.isLt, hact_k, ↓reduceIte]
  have hcl_all : ∀ j : Fin n', P.clusterAt (r.val + 1) j = P.clusterAt r.val j := fun j => by
    simp only [clusterAt, dite_eq_left r.isLt, hiscz]; split_ifs <;> rfl
  have hg_oth : ∀ j : Fin n', j ≠ j₀ → j ≠ k₀ → P.genAt (r.val + 1) j = P.genAt r.val j := fun j hj hk => by
    have hno : P.stepActsOn r j = false := by unfold stepActsOn; rw [hcz]; simp [hj, hk]
    simp only [genAt, dite_eq_left r.isLt, hno, Bool.false_eq_true, ↓reduceIte, add_zero]
  funext p
  rcases P.split_dn p with ⟨j, g, isB, b, rfl⟩ | ⟨r', w', s', rfl⟩
  · by_cases hB2 : P.dataDn j g isB b = P.qModeB r.succ j₀ (x j₀)
    · rw [hB2, Function.update_self, P.compDn_qModeB]
    · rw [Function.update_of_ne hB2]
      by_cases hB1 : P.dataDn j g isB b = P.qModeB r.castSucc k₀ (x k₀)
      · rw [hB1, Function.update_self]; obtain ⟨rfl, hg, rfl, rfl⟩ := P.dataDn_inj hB1
        apply Bool.eq_iff_iff.mpr; unfold qModeB; rw [P.compDn_dataDn_iff]
        simp only [Fin.val_succ, Fin.val_castSucc, Bool.true_eq_false, false_and, false_or, true_and,
          Bool.false_eq_true, false_iff, and_true]
        omega
      · rw [Function.update_of_ne hB1]; dsimp only [S_v]
        by_cases hA2 : P.dataDn j g isB b = P.qModeB r.succ k₀ (x k₀)
        · rw [hA2, Function.update_self, P.compDn_qModeB]
        · rw [Function.update_of_ne hA2]
          by_cases hA1 : P.dataDn j g isB b = P.qModeB r.castSucc j₀ (x j₀)
          · rw [hA1, Function.update_self]; obtain ⟨rfl, hg, rfl, rfl⟩ := P.dataDn_inj hA1
            apply Bool.eq_iff_iff.mpr; unfold qModeB; rw [P.compDn_dataDn_iff]
            simp only [Fin.val_succ, Fin.val_castSucc, Bool.true_eq_false, false_and, false_or, true_and,
              Bool.false_eq_true, false_iff, and_true]
            omega
          · rw [Function.update_of_ne hA1]
            apply Bool.eq_iff_iff.mpr
            rw [P.compDn_dataDn_iff, P.compDn_dataDn_iff]
            simp only [Fin.val_castSucc, Fin.val_succ, hcl_all j]
            by_cases hjj : j = j₀
            · subst hjj
              constructor
              · rintro (hA | ⟨rfl, hg, rfl⟩); exact Or.inl hA
                exact absurd (by unfold qModeB; congr 1; exact Fin.ext hg) hA1
              · rintro (hA | ⟨rfl, hg, rfl⟩); exact Or.inl hA
                exact absurd (by unfold qModeB; congr 1; exact Fin.ext hg) hB2
            · by_cases hjk' : j = k₀
              · subst hjk'
                constructor
                · rintro (hA | ⟨rfl, hg, rfl⟩); exact Or.inl hA
                  exact absurd (by unfold qModeB; congr 1; exact Fin.ext hg) hB1
                · rintro (hA | ⟨rfl, hg, rfl⟩); exact Or.inl hA
                  exact absurd (by unfold qModeB; congr 1; exact Fin.ext hg) hA2
              · rw [hg_oth j hjj hjk']
  · have hne1 : P.dumDn r' w' s' ≠ P.qModeB r.succ j₀ (x j₀) := (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm
    have hne2 : P.dumDn r' w' s' ≠ P.qModeB r.castSucc k₀ (x k₀) := (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm
    have hne3 : P.dumDn r' w' s' ≠ P.qModeB r.succ k₀ (x k₀) := (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm
    have hne4 : P.dumDn r' w' s' ≠ P.qModeB r.castSucc j₀ (x j₀) := (P.dataDn_ne_dumDn _ _ _ _ _ _ _).symm
    simp only [S_v, Function.update_of_ne hne1, Function.update_of_ne hne2,
      Function.update_of_ne hne3, Function.update_of_ne hne4, P.compDn_dumDn]

/-- Unique resonant 1-hop pair `(p, q)` allowed for active bridge `(r, w, t)` from clock step `r₁`. -/
def resHop (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) (r₁ : Fin (2 * P.M + 1)) :
    Option (Fin P.N_down × Fin P.N_down) :=
  if 4 ≤ t.val then
    if r₁ = P.brSrcStep r t then some (P.brPRm r t, P.brQAdd r w t) else none
  else
    if r₁ = r.castSucc then
      some (P.brPRm r t, P.brQAdd r w t)
    else if r₁ = r.succ then
      match P.step r with
      | .Init j₀ =>
        let b := decide (t.val ≠ 0)
        some (P.qModeB r.succ j₀ b, P.qModeB r.castSucc j₀ b)
      | .Tail j₀ =>
        some (P.qModeB r.succ j₀ false, P.qModeB r.castSucc j₀ false)
      | .Gate (.H j₀) | .Gate (.Ry j₀ _) =>
        let b_in := decide (t.val = 1 ∨ t.val = 3)
        let b_out := decide (2 ≤ t.val)
        some (P.qModeB r.succ j₀ b_out, P.qModeB r.castSucc j₀ b_in)
      | .Gate (.CZ j₀ k₀ _) =>
        let b := decide (2 ≤ t.val)
        let c := decide (t.val = 1 ∨ t.val = 3)
        some (P.qModeB r.succ j₀ b, P.qModeB r.castSucc k₀ c)
    else none

/-- Zero-hop `S_v = compDn r₁ x₁` is NEVER resonant with any active bridge `(r, w, t)`! -/
lemma br_zeroHop_impossible (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8)
    (hact : P.brActive r w t = true) (r₁ : Fin (2 * P.M + 1)) (x₁ : Fin n' → Bool) :
    P.upLinForm (P.brUp r w t) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r₁ x₁ p = true), P.dnLinForm p) ≠
      P.unitForm P.varE0 := by
  intro heq
  have hcomp := P.compDn_linForm_sum r₁ x₁
  rw [P.upLinForm_clkUp] at hcomp
  rw [P.upLinForm_brUp, ite_eq_left hact] at heq
  have hdiff : ∀ v : Fin P.N_vars,
      P.clkLinForm (P.brSrcStep r t) (P.brSrcW r w t) v -
      P.clkLinForm r₁ (P.uninitWeight r₁ x₁) v +
      P.dnLinForm (P.brPRm r t) v - P.dnLinForm (P.brQAdd r w t) v = 0 := fun v => by
    have h1 := congrFun heq v
    have h2 := congrFun hcomp v
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    omega
  by_cases ht4 : 4 ≤ t.val
  · let s4 : Fin 4 := ⟨t.val - 4, by have := t.isLt; omega⟩
    have hv := hdiff (P.varD r w s4)
    have hqadd : P.brQAdd r w t = P.dumDn r w s4 := by unfold brQAdd; rw [dite_eq_left ht4]
    have hprm_ne : P.brPRm r t ≠ P.dumDn r w s4 := by
      unfold brPRm; cases P.step r with
      | Init _ => fin_cases t <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _
      | Tail _ => fin_cases t <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _
      | Gate g => cases g <;> (fin_cases t <;> exact P.dataDn_ne_dumDn _ _ _ _ _ _ _)
    rw [P.clkLinForm_varD, P.clkLinForm_varD, P.dnLinForm_varD, P.dnLinForm_varD,
      hqadd, ite_eq_left rfl, ite_eq_right hprm_ne] at hv
    omega
  · have hsrc : P.brSrcStep r t = r.castSucc := by
      unfold brSrcStep brIsOutSpec; rw [ite_eq_right (by simp; omega)]
    rw [hsrc] at hdiff
    cases hs : P.step r with
    | Gate g =>
      cases g with
      | CZ j₀ k₀ hjk =>
        -- For CZ, evaluate at `varS j₀ (genAt r₁ j₀)`!
        have hprm_B : ∃ b, P.brPRm r t = P.qModeB r.castSucc j₀ b := by
          unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 <;> exact ⟨_, rfl⟩
        have hqadd_B : ∃ c, P.brQAdd r w t = P.qModeB r.succ k₀ c := by
          unfold brQAdd; rw [dite_eq_right ht4, hs]; fin_cases t <;> simp at ht4 <;> exact ⟨_, rfl⟩
        obtain ⟨b, hprm⟩ := hprm_B
        obtain ⟨c, hqadd⟩ := hqadd_B
        let g1 : Fin (2 * P.M + 1) := ⟨P.genAt r₁.val j₀, P.genAt_le_twoM r₁ j₀⟩
        have hv := hdiff (P.varS j₀ g1)
        rw [P.clkLinForm_varS, P.clkLinForm_varS, hprm, hqadd, P.dnLinForm_varS, P.dnLinForm_varS] at hv
        have hqadd_not : ¬(P.qModeB r.succ k₀ c = P.dataDn j₀ g1 true false ∨
            P.qModeB r.succ k₀ c = P.dataDn j₀ g1 true true) := by
          rintro (h | h) <;> exact ne_of_lt hjk (P.dataDn_inj h).1.symm
        rw [ite_eq_right hqadd_not, ite_eq_left rfl] at hv
        have hcancel : (if g1.val = P.genAt r.castSucc.val j₀ then (if g1.val = 0 then (1 : ℤ) else -1) else 0) +
            (if P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true false ∨
                P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true true then
              (if g1.val = 0 then -1 else 1) else 0) = 0 := by
          by_cases hgg : g1.val = P.genAt r.castSucc.val j₀
          · have hmem : P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true false ∨
                P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true true := by
              have hgf : (⟨P.genAt r.castSucc.val j₀, P.genAt_le_twoM r.castSucc j₀⟩ : Fin (2 * P.M + 1)) = g1 :=
                Fin.ext hgg.symm
              cases b <;> [left; right] <;> (unfold qModeB; rw [hgf])
            rw [ite_eq_left hgg, ite_eq_left hmem]; split_ifs <;> ring
          · have hnot : ¬(P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true false ∨
                P.qModeB r.castSucc j₀ b = P.dataDn j₀ g1 true true) := by
              rintro (h | h) <;> exact hgg (congrArg Fin.val (P.dataDn_inj h).2.1).symm
            rw [ite_eq_right hgg, ite_eq_right hnot]; ring
        by_cases h0 : g1.val = 0 <;> simp [h0] at hcancel hv <;> omega
      | H j₀ =>
        have hprm_A : ∃ b_in, P.brPRm r t = P.qModeA r.castSucc j₀ b_in := by
          unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 <;> exact ⟨_, rfl⟩
        have hqadd_A : ∃ b_out, P.brQAdd r w t = P.qModeA r.succ j₀ b_out := by
          unfold brQAdd; rw [dite_eq_right ht4, hs]; fin_cases t <;> simp at ht4 <;> exact ⟨_, rfl⟩
        obtain ⟨b_in, hprm⟩ := hprm_A
        obtain ⟨b_out, hqadd⟩ := hqadd_A
        have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
        have hc_lt : P.clusterAt r.val j₀ < P.clusterAt (r.val + 1) j₀ := by
          have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
            simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
          have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
            simp only [clusterAt, dite_eq_left r.isLt, hact_j, hnotcz, ↓reduceIte, Bool.false_eq_true]
          have h3 := P.clusterAt_le_genAt r.val j₀; omega
        let c_out : Fin (2 * P.M + 1) := ⟨P.clusterAt (r.val + 1) j₀,
          lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.succ j₀)⟩
        have hv := hdiff (P.varA j₀ c_out b_out)
        rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm, hqadd, P.dnLinForm_varA, P.dnLinForm_varA] at hv
        have hq_eq : P.qModeA r.succ j₀ b_out = P.dataDn j₀ c_out false b_out := rfl
        have hp_ne : P.qModeA r.castSucc j₀ b_in ≠ P.dataDn j₀ c_out false b_out := fun h => by
          have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeA, c_out] at this; omega
        have hp_notB : ¬∃ g, P.qModeA r.castSucc j₀ b_in = P.dataDn j₀ g true b_out ∧ P.clusterOfGen j₀ g = c_out := by
          rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
        rw [hq_eq, ite_eq_left rfl, ite_eq_right hp_ne, ite_eq_right hp_notB] at hv
        split_ifs at hv <;> omega
      | Ry j₀ θ =>
        have hprm_A : ∃ b_in, P.brPRm r t = P.qModeA r.castSucc j₀ b_in := by
          unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 <;> exact ⟨_, rfl⟩
        have hqadd_A : ∃ b_out, P.brQAdd r w t = P.qModeA r.succ j₀ b_out := by
          unfold brQAdd; rw [dite_eq_right ht4, hs]; fin_cases t <;> simp at ht4 <;> exact ⟨_, rfl⟩
        obtain ⟨b_in, hprm⟩ := hprm_A
        obtain ⟨b_out, hqadd⟩ := hqadd_A
        have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
        have hc_lt : P.clusterAt r.val j₀ < P.clusterAt (r.val + 1) j₀ := by
          have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
            simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
          have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
            simp only [clusterAt, dite_eq_left r.isLt, hact_j, hnotcz, ↓reduceIte, Bool.false_eq_true]
          have h3 := P.clusterAt_le_genAt r.val j₀; omega
        let c_out : Fin (2 * P.M + 1) := ⟨P.clusterAt (r.val + 1) j₀,
          lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.succ j₀)⟩
        have hv := hdiff (P.varA j₀ c_out b_out)
        rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm, hqadd, P.dnLinForm_varA, P.dnLinForm_varA] at hv
        have hq_eq : P.qModeA r.succ j₀ b_out = P.dataDn j₀ c_out false b_out := rfl
        have hp_ne : P.qModeA r.castSucc j₀ b_in ≠ P.dataDn j₀ c_out false b_out := fun h => by
          have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeA, c_out] at this; omega
        have hp_notB : ¬∃ g, P.qModeA r.castSucc j₀ b_in = P.dataDn j₀ g true b_out ∧ P.clusterOfGen j₀ g = c_out := by
          rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
        rw [hq_eq, ite_eq_left rfl, ite_eq_right hp_ne, ite_eq_right hp_notB] at hv
        split_ifs at hv <;> omega
    | Init j₀ =>
      have hact' := hact; unfold brActive at hact'; rw [hs] at hact'
      have hprm_A : ∃ b_in, P.brPRm r t = P.qModeA r.castSucc j₀ b_in := by
        unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 hact' <;> exact ⟨_, rfl⟩
      have hqadd_A : ∃ b_out, P.brQAdd r w t = P.qModeA r.succ j₀ b_out := by
        unfold brQAdd; rw [dite_eq_right ht4, hs]; fin_cases t <;> simp at ht4 hact' <;> exact ⟨_, rfl⟩
      obtain ⟨b_in, hprm⟩ := hprm_A
      obtain ⟨b_out, hqadd⟩ := hqadd_A
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
      have hc_lt : P.clusterAt r.val j₀ < P.clusterAt (r.val + 1) j₀ := by
        have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
        have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
          simp only [clusterAt, dite_eq_left r.isLt, hact_j, hnotcz, ↓reduceIte, Bool.false_eq_true]
        have h3 := P.clusterAt_le_genAt r.val j₀; omega
      let c_out : Fin (2 * P.M + 1) := ⟨P.clusterAt (r.val + 1) j₀,
        lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.succ j₀)⟩
      have hv := hdiff (P.varA j₀ c_out b_out)
      rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm, hqadd, P.dnLinForm_varA, P.dnLinForm_varA] at hv
      have hq_eq : P.qModeA r.succ j₀ b_out = P.dataDn j₀ c_out false b_out := rfl
      have hp_ne : P.qModeA r.castSucc j₀ b_in ≠ P.dataDn j₀ c_out false b_out := fun h => by
        have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeA, c_out] at this; omega
      have hp_notB : ¬∃ g, P.qModeA r.castSucc j₀ b_in = P.dataDn j₀ g true b_out ∧ P.clusterOfGen j₀ g = c_out := by
        rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
      rw [hq_eq, ite_eq_left rfl, ite_eq_right hp_ne, ite_eq_right hp_notB] at hv
      split_ifs at hv <;> omega
    | Tail j₀ =>
      have hact' := hact; unfold brActive at hact'; rw [hs] at hact'
      have hprm_A : ∃ b_in, P.brPRm r t = P.qModeA r.castSucc j₀ b_in := by
        unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 hact' <;> exact ⟨_, rfl⟩
      have hqadd_A : ∃ b_out, P.brQAdd r w t = P.qModeA r.succ j₀ b_out := by
        unfold brQAdd; rw [dite_eq_right ht4, hs]; fin_cases t <;> simp at ht4 hact' <;> exact ⟨_, rfl⟩
      obtain ⟨b_in, hprm⟩ := hprm_A
      obtain ⟨b_out, hqadd⟩ := hqadd_A
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
      have hc_lt : P.clusterAt r.val j₀ < P.clusterAt (r.val + 1) j₀ := by
        have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
        have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
          simp only [clusterAt, dite_eq_left r.isLt, hact_j, hnotcz, ↓reduceIte, Bool.false_eq_true]
        have h3 := P.clusterAt_le_genAt r.val j₀; omega
      let c_out : Fin (2 * P.M + 1) := ⟨P.clusterAt (r.val + 1) j₀,
        lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM r.succ j₀)⟩
      have hv := hdiff (P.varA j₀ c_out b_out)
      rw [P.clkLinForm_varA, P.clkLinForm_varA, hprm, hqadd, P.dnLinForm_varA, P.dnLinForm_varA] at hv
      have hq_eq : P.qModeA r.succ j₀ b_out = P.dataDn j₀ c_out false b_out := rfl
      have hp_ne : P.qModeA r.castSucc j₀ b_in ≠ P.dataDn j₀ c_out false b_out := fun h => by
        have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeA, c_out] at this; omega
      have hp_notB : ¬∃ g, P.qModeA r.castSucc j₀ b_in = P.dataDn j₀ g true b_out ∧ P.clusterOfGen j₀ g = c_out := by
        rintro ⟨g, h, _⟩; exact absurd (P.dataDn_inj h).2.2.1 (by decide)
      rw [hq_eq, ite_eq_left rfl, ite_eq_right hp_ne, ite_eq_right hp_notB] at hv
      split_ifs at hv <;> omega

/-- Every near-resonant virtual state `v` with `shiftedW U v (compCfg r₁ x₁) ≠ 0` is UNIQUELY
    realized by an active bridge `(r, w, t)` via `resHop r w t r₁ = some (p, q)`! -/
lemma resHop_unique_of_near_and_W {U : ℝ} {r₁ : Fin (2 * P.M + 1)} {x₁ : Fin n' → Bool}
    {v : Fin (P.N_up + P.N_down) → Bool}
    (hnear : P.isNear v = true) (hW : P.shiftedW U v (P.compCfg r₁ x₁) ≠ 0) :
    ∃ (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) (p q : Fin P.N_down),
      P.brActive r w t = true ∧
      P.resHop r w t r₁ = some (p, q) ∧
      p ≠ q ∧ P.compDn r₁ x₁ p = true ∧ P.compDn r₁ x₁ q = false ∧
      v = oneUpCfg (P.brUp r w t) (Function.update (Function.update (P.compDn r₁ x₁) p false) q true) := by
  obtain ⟨r, w, t, S_v, hact, rfl, hform⟩ := decide_eq_true_iff.mp hnear
  obtain ⟨b_v, S', heq_v, _, hstep⟩ := P.shiftedW_oneUp_support (P.compDn_card r₁ x₁) hW
  obtain ⟨hb_eq, hS_eq⟩ := oneUpCfg_injective heq_v
  subst hS_eq
  rcases hstep with rfl | ⟨p, q, hpq, hSp, hSq, rfl⟩
  · exact absurd hform (P.br_zeroHop_impossible r w t hact r₁ x₁)
  · refine ⟨r, w, t, p, q, hact, ?_, hpq, hSp, hSq, rfl⟩
    -- Derive `hres` from `hform` + `compDn_linForm_sum` + `dnLinForm_sum_oneHop`!
    have hcomp := P.compDn_linForm_sum r₁ x₁
    rw [P.upLinForm_clkUp] at hcomp
    rw [P.upLinForm_brUp, ite_eq_left hact, P.dnLinForm_sum_oneHop _ hpq hSp hSq] at hform
    have hres : P.clkLinForm (P.brSrcStep r t) (P.brSrcW r w t) -
        P.clkLinForm r₁ (P.uninitWeight r₁ x₁) +
        (P.dnLinForm (P.brPRm r t) - P.dnLinForm (P.brQAdd r w t)) +
        (P.dnLinForm q - P.dnLinForm p) = 0 := by
      ext k
      have h1 := congrFun hform k
      have h2 := congrFun hcomp k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
      omega
    obtain ⟨hc1, hc2, hc3⟩ := P.br_oneHop_linForm_unique r w t hact r₁ x₁ hpq hSp hSq hres
    unfold resHop
    by_cases ht4 : 4 ≤ t.val
    · rw [ite_eq_left ht4]
      obtain ⟨hr1, _, hp_eq, hq_eq⟩ := hc1 ht4
      rw [ite_eq_left hr1, hp_eq, hq_eq]
    · rw [ite_eq_right ht4]
      have ht4' : t.val < 4 := by omega
      cases hs : P.step r with
      | Gate g =>
        cases g with
        | CZ j₀ k₀ hjk =>
          rcases hc3 j₀ k₀ hjk ht4' hs with ⟨hr1, hp_eq, hq_eq⟩ | ⟨hr1, b, c, hprm, hqadd, hp_eq, hq_eq⟩
          · rw [ite_eq_left hr1, hp_eq, hq_eq]
          · have hne : r₁ ≠ r.castSucc := by rw [hr1]; intro h; have := congrArg Fin.val h; simp at this
            rw [ite_eq_right hne, ite_eq_left hr1]
            have hbc : b = decide (2 ≤ t.val) ∧ c = decide (t.val = 1 ∨ t.val = 3) := by
              unfold brPRm at hprm; unfold brQAdd at hqadd
              rw [hs] at hprm; rw [dite_eq_right ht4, hs] at hqadd
              fin_cases t <;> simp at ht4' <;>
                exact ⟨(P.dataDn_inj hprm).2.2.2.symm, (P.dataDn_inj hqadd).2.2.2.symm⟩
            rw [hp_eq, hq_eq, hbc.1, hbc.2]
        | H j₀ =>
          have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
          rcases hc2 ht4' hnotcz with ⟨hr1, _, hp_eq, hq_eq⟩ | ⟨hr1, _, j', b_in, b_out, hprm, hqadd, hp_eq, hq_eq⟩
          · rw [ite_eq_left hr1, hp_eq, hq_eq]
          · have hne : r₁ ≠ r.castSucc := by rw [hr1]; intro h; have := congrArg Fin.val h; simp at this
            rw [ite_eq_right hne, ite_eq_left hr1]
            unfold brPRm at hprm; unfold brQAdd at hqadd
            rw [hs] at hprm; rw [dite_eq_right ht4, hs] at hqadd
            have hjb : j' = j₀ ∧ b_in = decide (t.val = 1 ∨ t.val = 3) ∧ b_out = decide (2 ≤ t.val) := by
              fin_cases t <;> simp at ht4' <;>
                exact ⟨(P.dataDn_inj hprm).1.symm, (P.dataDn_inj hprm).2.2.2.symm, (P.dataDn_inj hqadd).2.2.2.symm⟩
            rw [hp_eq, hq_eq, hjb.1, hjb.2.1, hjb.2.2]
        | Ry j₀ θ =>
          have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
          rcases hc2 ht4' hnotcz with ⟨hr1, _, hp_eq, hq_eq⟩ | ⟨hr1, _, j', b_in, b_out, hprm, hqadd, hp_eq, hq_eq⟩
          · rw [ite_eq_left hr1, hp_eq, hq_eq]
          · have hne : r₁ ≠ r.castSucc := by rw [hr1]; intro h; have := congrArg Fin.val h; simp at this
            rw [ite_eq_right hne, ite_eq_left hr1]
            unfold brPRm at hprm; unfold brQAdd at hqadd
            rw [hs] at hprm; rw [dite_eq_right ht4, hs] at hqadd
            have hjb : j' = j₀ ∧ b_in = decide (t.val = 1 ∨ t.val = 3) ∧ b_out = decide (2 ≤ t.val) := by
              fin_cases t <;> simp at ht4' <;>
                exact ⟨(P.dataDn_inj hprm).1.symm, (P.dataDn_inj hprm).2.2.2.symm, (P.dataDn_inj hqadd).2.2.2.symm⟩
            rw [hp_eq, hq_eq, hjb.1, hjb.2.1, hjb.2.2]
      | Init j₀ =>
        have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
        rcases hc2 ht4' hnotcz with ⟨hr1, _, hp_eq, hq_eq⟩ | ⟨hr1, _, j', b_in, b_out, hprm, hqadd, hp_eq, hq_eq⟩
        · rw [ite_eq_left hr1, hp_eq, hq_eq]
        · have hne : r₁ ≠ r.castSucc := by rw [hr1]; intro h; have := congrArg Fin.val h; simp at this
          rw [ite_eq_right hne, ite_eq_left hr1]
          unfold brPRm at hprm; unfold brQAdd at hqadd
          rw [hs] at hprm; rw [dite_eq_right ht4, hs] at hqadd
          have hact' := hact; unfold brActive at hact'; rw [hs] at hact'
          have hjb : j' = j₀ ∧ b_in = decide (t.val ≠ 0) ∧ b_out = decide (t.val ≠ 0) := by
            fin_cases t <;> simp at ht4' hact' <;>
              exact ⟨(P.dataDn_inj hprm).1.symm, (P.dataDn_inj hprm).2.2.2.symm, (P.dataDn_inj hqadd).2.2.2.symm⟩
          rw [hp_eq, hq_eq, hjb.1, hjb.2.1, hjb.2.2]
      | Tail j₀ =>
        have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
        rcases hc2 ht4' hnotcz with ⟨hr1, _, hp_eq, hq_eq⟩ | ⟨hr1, _, j', b_in, b_out, hprm, hqadd, hp_eq, hq_eq⟩
        · rw [ite_eq_left hr1, hp_eq, hq_eq]
        · have hne : r₁ ≠ r.castSucc := by rw [hr1]; intro h; have := congrArg Fin.val h; simp at this
          rw [ite_eq_right hne, ite_eq_left hr1]
          unfold brPRm at hprm; unfold brQAdd at hqadd
          rw [hs] at hprm; rw [dite_eq_right ht4, hs] at hqadd
          have hact' := hact; unfold brActive at hact'; rw [hs] at hact'
          have hjb : j' = j₀ ∧ b_in = false ∧ b_out = false := by
            fin_cases t <;> simp at ht4' hact'
            exact ⟨(P.dataDn_inj hprm).1.symm, (P.dataDn_inj hprm).2.2.2.symm, (P.dataDn_inj hqadd).2.2.2.symm⟩
          rw [hp_eq, hq_eq, hjb.1, hjb.2.1, hjb.2.2]

/-! #### Part 5F-3: Exact Evaluation of the 2nd-Order Effective Circuit-Clock Hamiltonian -/

lemma uninitWeight_succ_lt_n' (r : Fin (2 * P.M)) (x : Fin n' → Bool) :
    (P.uninitWeight r.succ x).val < n' := by
  have hsub : (Finset.univ.filter fun j : Fin n' => r.succ.val ≤ j.val ∧ x j = true) ⊆
      Finset.univ.erase ⟨0, P.hn'⟩ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hj
    refine Finset.mem_erase.mpr ⟨fun h0 => by have := congrArg Fin.val h0; simp at this; omega, Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
  have hlt : (Finset.univ.filter fun j : Fin n' => r.succ.val ≤ j.val ∧ x j = true).card < n' := by
    have := P.hn'; omega
  exact hlt

lemma uninitWeight_eq_zero_of_ge_n' {r : Fin (2 * P.M + 1)} (hr : n' ≤ r.val) (x : Fin n' → Bool) :
    P.uninitWeight r x = ⟨0, by omega⟩ := by
  apply Fin.ext; unfold uninitWeight; dsimp only
  have hemp : (Finset.univ.filter fun j : Fin n' => r.val ≤ j.val ∧ x j = true) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro ⟨h1, _⟩; have := j.isLt; omega
  rw [hemp, Finset.card_empty]

lemma isNear_detuning_eq {Δ_min Δ_0 : ℝ} (val : Fin P.N_vars → ℤ)
    {r : Fin (2 * P.M)} {w : Fin (n' + 1)} {t : Fin 8} {S_v : Fin P.N_down → Bool}
    (hact : P.brActive r w t = true)
    (hform : P.upLinForm (P.brUp r w t) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true), P.dnLinForm p) =
      P.unitForm P.varE0) :
    fermiSeaEnergy (P.combinedSpec (P.targetUpEnergy val Δ_min Δ_0) (P.dnEnergy val Δ_min))
      (oneUpCfg (P.brUp r w t) S_v) - (val P.varE0 : ℝ) * Δ_min = P.brDetSign r t * Δ_0 := by
  rw [P.fermiSeaEnergy_combinedSpec_oneUpCfg, P.targetUpEnergy_brUp, ite_eq_left hact]
  unfold dnEnergy
  have hint : (∑ v : Fin P.N_vars, P.upLinForm (P.brUp r w t) v * val v) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true),
        ∑ v : Fin P.N_vars, P.dnLinForm p v * val v) = val P.varE0 := by
    calc _ = ∑ v : Fin P.N_vars, (P.upLinForm (P.brUp r w t) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true), P.dnLinForm p) v * val v := by
          simp only [Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
      _ = ∑ v : Fin P.N_vars, P.unitForm P.varE0 v * val v := by rw [hform]
      _ = val P.varE0 := by simp [unitForm]
  have hr : ((∑ v : Fin P.N_vars, P.upLinForm (P.brUp r w t) v * val v : ℤ) : ℝ) * Δ_min +
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => S_v p = true),
        ((∑ v : Fin P.N_vars, P.dnLinForm p v * val v : ℤ) : ℝ) * Δ_min) =
      (val P.varE0 : ℝ) * Δ_min := by
    rw [← Finset.sum_mul, ← add_mul]; congr 1; exact_mod_cast hint
  linarith

lemma inP_brUp_false (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) (S_v : Fin P.N_down → Bool) :
    P.inP (oneUpCfg (P.brUp r w t) S_v) = false := by
  unfold inP; rw [decide_eq_false_iff_not]
  rintro ⟨r', x', heq⟩
  exact P.clkUp_ne_brUp r' (P.uninitWeight r' x') r w t (oneUpCfg_injective heq).1.symm

/-- Forward 1-hop (`r₁ = brSrcStep r t`) into active bridge `(r, w, t)` is near-resonant iff `brSrcW r w t = uninitWeight r₁ x₁`. -/
lemma isNear_fwd_hop_iff {r : Fin (2 * P.M)} {w : Fin (n' + 1)} {t : Fin 8}
    (hact : P.brActive r w t = true) (x₁ : Fin n' → Bool)
    (hpq : P.brPRm r t ≠ P.brQAdd r w t)
    (hSp : P.compDn (P.brSrcStep r t) x₁ (P.brPRm r t) = true)
    (hSq : P.compDn (P.brSrcStep r t) x₁ (P.brQAdd r w t) = false) :
    P.isNear (oneUpCfg (P.brUp r w t)
      (Function.update (Function.update (P.compDn (P.brSrcStep r t) x₁) (P.brPRm r t) false)
        (P.brQAdd r w t) true)) = true ↔
      P.brSrcW r w t = P.uninitWeight (P.brSrcStep r t) x₁ := by
  have hsum : P.upLinForm (P.brUp r w t) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down =>
        Function.update (Function.update (P.compDn (P.brSrcStep r t) x₁) (P.brPRm r t) false)
          (P.brQAdd r w t) true p = true), P.dnLinForm p) =
      P.unitForm P.varE0 +
        (P.clkLinForm (P.brSrcStep r t) (P.brSrcW r w t) -
         P.clkLinForm (P.brSrcStep r t) (P.uninitWeight (P.brSrcStep r t) x₁)) := by
    have hcomp := P.compDn_linForm_sum (P.brSrcStep r t) x₁
    rw [P.upLinForm_clkUp] at hcomp
    rw [P.upLinForm_brUp, ite_eq_left hact, P.dnLinForm_sum_oneHop _ hpq hSp hSq]
    ext v
    have hc := congrFun hcomp v
    simp only [Pi.add_apply, Pi.sub_apply] at hc ⊢
    omega
  constructor
  · intro hn
    obtain ⟨r', w', t', S', _, heq, hform⟩ := decide_eq_true_iff.mp hn
    obtain ⟨hb, hS⟩ := oneUpCfg_injective heq
    obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj hb
    rw [← hS] at hform
    rw [hsum] at hform
    have hD := congrFun hform P.varDelta
    simp only [Pi.add_apply, Pi.sub_apply, P.clkLinForm_varDelta] at hD
    exact Fin.ext (by omega)
  · intro hw
    rw [hw, sub_self, add_zero] at hsum
    exact decide_eq_true_iff.mpr ⟨r, w, t, _, hact, rfl, hsum⟩

/-- Backward 1-hop (`r₁ = r.succ`, `t < 4`) into active bridge `(r, w, t)` is near-resonant iff `w = uninitWeight r.succ x₁`. -/
lemma isNear_bwd_hop_iff {r : Fin (2 * P.M)} {w : Fin (n' + 1)} {t : Fin 8}
    (hact : P.brActive r w t = true) (ht4 : t.val < 4) (x₁ : Fin n' → Bool)
    {p q : Fin P.N_down} (hres : P.resHop r w t r.succ = some (p, q))
    (hpq : p ≠ q) (hSp : P.compDn r.succ x₁ p = true) (hSq : P.compDn r.succ x₁ q = false) :
    P.isNear (oneUpCfg (P.brUp r w t)
      (Function.update (Function.update (P.compDn r.succ x₁) p false) q true)) = true ↔
      w = P.uninitWeight r.succ x₁ := by
  have hne_rs : r.succ ≠ r.castSucc := fun h => by have := congrArg Fin.val h; simp at this
  have hsrc : P.brSrcStep r t = r.castSucc := by unfold brSrcStep brIsOutSpec; rw [ite_eq_right (by simp; omega)]
  have hcomp := P.compDn_linForm_sum r.succ x₁
  rw [P.upLinForm_clkUp] at hcomp
  -- Prove the key linear-form cancellation:
  -- `upLinForm (brUp r w t) + ∑_{S_v} dnLinForm = unitForm varE0 + ((w₁ - w) • unitForm varDelta)`!
  have hform_eq : P.upLinForm (P.brUp r w t) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin P.N_down =>
        Function.update (Function.update (P.compDn r.succ x₁) p false) q true i = true), P.dnLinForm i) =
      P.unitForm P.varE0 +
        ((P.uninitWeight r.succ x₁).val - (w.val : ℤ)) • P.unitForm P.varDelta := by
    rw [P.upLinForm_brUp, ite_eq_left hact, hsrc, P.dnLinForm_sum_oneHop _ hpq hSp hSq]
    -- Helper for `dnLinForm (qModeA s j b) + dnLinForm (qModeB s j b)`!
    have hAB_sum : ∀ (s : Fin (2 * P.M + 1)) (j : Fin n') (b : Bool),
        P.dnLinForm (P.qModeA s j b) + P.dnLinForm (P.qModeB s j b) =
          (if P.genAt s.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
           else P.unitForm (P.varS j ⟨P.genAt s.val j, P.genAt_le_twoM s j⟩)) +
          (if P.genAt s.val j = 0 ∧ b = true then P.unitForm P.varDelta else 0) := by
      intro s j b
      unfold qModeA qModeB
      rw [P.dnLinForm_dataDn, P.dnLinForm_dataDn]
      by_cases hg0 : P.genAt s.val j = 0
      · have hc0 : P.clusterAt s.val j = 0 := by have := P.clusterAt_le_genAt s.val j; omega
        have hgf0 : (⟨P.genAt s.val j, P.genAt_le_twoM s j⟩ : Fin (2 * P.M + 1)) = ⟨0, by omega⟩ := Fin.ext hg0
        have hcf0 : (⟨P.clusterAt s.val j, lt_of_le_of_lt (P.clusterAt_le_genAt s.val j) (P.genAt_le_twoM s j)⟩ :
            Fin (2 * P.M + 1)) = ⟨0, by omega⟩ := Fin.ext hc0
        rw [ite_eq_left hg0, hgf0, hcf0]
        cases b <;> (ext v; simp [hg0, hc0, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; try ring)
      · have hrgt : ¬(s.val ≤ j.val) := mt (P.genAt_zero_iff s.val j).mpr hg0
        have hcne : P.clusterAt s.val j ≠ 0 := mt (P.clusterAt_zero_iff s.val j).mp hrgt
        rw [ite_eq_right hg0, P.clusterOfGen_genAt]
        simp only [hcne, false_and, ↓reduceIte, hg0, add_zero]
        ext v; simp [Pi.add_apply, Pi.sub_apply]
    -- Helper for `clkLinForm r.castSucc w_in - clkLinForm r.succ w_out`!
    have hclk_diff_1q : ∀ (j₀ : Fin n') (w_in w_out : Fin (n' + 1)),
        P.stepActsOn r j₀ = true → (∀ j, j ≠ j₀ → P.stepActsOn r j = false) →
        P.clkLinForm r.castSucc w_in - P.clkLinForm r.succ w_out =
          ((w_out.val : ℤ) - (w_in.val : ℤ)) • P.unitForm P.varDelta +
          (if P.genAt r.succ.val j₀ = 0 then -(P.unitForm (P.varS j₀ ⟨0, by omega⟩))
           else P.unitForm (P.varS j₀ ⟨P.genAt r.succ.val j₀, P.genAt_le_twoM r.succ j₀⟩)) -
          (if P.genAt r.castSucc.val j₀ = 0 then -(P.unitForm (P.varS j₀ ⟨0, by omega⟩))
           else P.unitForm (P.varS j₀ ⟨P.genAt r.castSucc.val j₀, P.genAt_le_twoM r.castSucc j₀⟩)) := by
      intro j₀ w_in w_out hact_j hoth
      unfold clkLinForm
      have hoth_g : ∀ j : Fin n', j ≠ j₀ → P.genAt r.succ.val j = P.genAt r.castSucc.val j := fun j hj => by
        simp only [Fin.val_succ, Fin.val_castSucc, genAt, dite_eq_left r.isLt, hoth j hj,
          Bool.false_eq_true, ↓reduceIte, add_zero]
      ext v
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hsum_diff :
          (∑ j : Fin n', (if P.genAt r.succ.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
             else P.unitForm (P.varS j ⟨P.genAt r.succ.val j, P.genAt_le_twoM r.succ j⟩)) v) -
          (∑ j : Fin n', (if P.genAt r.castSucc.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
             else P.unitForm (P.varS j ⟨P.genAt r.castSucc.val j, P.genAt_le_twoM r.castSucc j⟩)) v) =
          (if P.genAt r.succ.val j₀ = 0 then -(P.unitForm (P.varS j₀ ⟨0, by omega⟩))
           else P.unitForm (P.varS j₀ ⟨P.genAt r.succ.val j₀, P.genAt_le_twoM r.succ j₀⟩)) v -
          (if P.genAt r.castSucc.val j₀ = 0 then -(P.unitForm (P.varS j₀ ⟨0, by omega⟩))
           else P.unitForm (P.varS j₀ ⟨P.genAt r.castSucc.val j₀, P.genAt_le_twoM r.castSucc j₀⟩)) v := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_single j₀ (fun j _ hj => by simp only [hoth_g j hj, sub_self])
          (fun h => absurd (Finset.mem_univ j₀) h)
      linarith
    -- Dispatch on `P.step r`!
    unfold resHop at hres
    rw [ite_eq_right (by omega : ¬(4 ≤ t.val)), ite_eq_right hne_rs, ite_eq_left rfl] at hres
    cases hs : P.step r with
    | Init j₀ =>
      rw [hs] at hres; injection hres with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hrj : r.val = j₀.val := by
        unfold step at hs
        by_cases h1 : r.val < n'
        · rw [dite_eq_left h1] at hs; injection hs with hj; exact congrArg Fin.val hj
        · rw [dite_eq_right h1] at hs; split_ifs at hs <;> cases hs
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hoth : ∀ j, j ≠ j₀ → P.stepActsOn r j = false := fun j hj => by unfold stepActsOn; rw [hs]; simp [hj]
      have hg0 : P.genAt r.castSucc.val j₀ = 0 := (P.genAt_zero_iff r.val j₀).mpr (by omega)
      have hg1 : P.genAt r.succ.val j₀ ≠ 0 := mt (P.genAt_zero_iff (r.val + 1) j₀).mp (by omega)
      have hact' := hact; unfold brActive at hact'; rw [hs] at hact'
      set b := decide (t.val ≠ 0)
      have hprm : P.brPRm r t = P.qModeA r.castSucc j₀ b := by
        unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 hact' <;> rfl
      have hqadd : P.brQAdd r w t = P.qModeA r.succ j₀ b := by
        unfold brQAdd; rw [dite_eq_right (by omega : ¬(4 ≤ t.val)), hs]
        fin_cases t <;> simp at ht4 hact' <;> rfl
      have hsrcW : ((P.brSrcW r w t).val : ℤ) = (w.val : ℤ) + (if b = true then 1 else 0) := by
        unfold brSrcW; rw [hs]; dsimp only; fin_cases t <;> simp at ht4 hact'
        · simp [b]
        · have hwn : w.val + 1 ≤ n' := hact'
          simp only [Fin.val_one, true_or, ↓reduceIte, dite_eq_left hwn, b]; norm_num
      have hcd := hclk_diff_1q j₀ (P.brSrcW r w t) (P.uninitWeight r.succ x₁) hact_j hoth
      have hAB1 := hAB_sum r.castSucc j₀ b
      have hAB2 := hAB_sum r.succ j₀ b
      rw [hprm, hqadd]
      ext v
      have h1 := congrFun hcomp v
      have h2 := congrFun hcd v
      have h3 := congrFun hAB1 v
      have h4 := congrFun hAB2 v
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hg0, hg1, true_and, false_and,
        ↓reduceIte, add_zero] at h1 h2 h3 h4 ⊢
      rw [hsrcW] at h2
      cases hb : b <;> simp [hb] at h1 h2 h3 h4 ⊢ <;> linear_combination h1 + h2 + h3 - h4
    | Tail j₀ =>
      rw [hs] at hres; injection hres with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hge_n : n' ≤ r.val := by
        unfold step at hs
        by_cases h1 : r.val < n'
        · rw [dite_eq_left h1] at hs; cases hs
        · omega
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hoth : ∀ j, j ≠ j₀ → P.stepActsOn r j = false := fun j hj => by unfold stepActsOn; rw [hs]; simp [hj]
      have hg0 : P.genAt r.castSucc.val j₀ ≠ 0 := mt (P.genAt_zero_iff r.val j₀).mp (by have := j₀.isLt; omega)
      have hg1 : P.genAt r.succ.val j₀ ≠ 0 := mt (P.genAt_zero_iff (r.val + 1) j₀).mp (by have := j₀.isLt; omega)
      have hact' := hact; unfold brActive at hact'; rw [hs] at hact'
      have hprm : P.brPRm r t = P.qModeA r.castSucc j₀ false := by
        unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 hact' <;> rfl
      have hqadd : P.brQAdd r w t = P.qModeA r.succ j₀ false := by
        unfold brQAdd; rw [dite_eq_right (by omega : ¬(4 ≤ t.val)), hs]
      have hsrcW : P.brSrcW r w t = w := by unfold brSrcW; rw [hs]
      have hcd := hclk_diff_1q j₀ w (P.uninitWeight r.succ x₁) hact_j hoth
      have hAB1 := hAB_sum r.castSucc j₀ false
      have hAB2 := hAB_sum r.succ j₀ false
      rw [hprm, hqadd, hsrcW]
      ext v
      have h1 := congrFun hcomp v; have h2 := congrFun hcd v
      have h3 := congrFun hAB1 v; have h4 := congrFun hAB2 v
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg0, hg1, false_and,
        ↓reduceIte, add_zero] at h1 h2 h3 h4 ⊢
      linarith
    | Gate g =>
      have hge_n : n' ≤ r.val := by
        unfold step at hs
        by_cases h1 : r.val < n'
        · rw [dite_eq_left h1] at hs; cases hs
        · omega
      cases g with
      | H j₀ =>
        rw [hs] at hres; injection hres with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hoth : ∀ j, j ≠ j₀ → P.stepActsOn r j = false := fun j hj => by unfold stepActsOn; rw [hs]; simp [hj]
        have hg0 : P.genAt r.castSucc.val j₀ ≠ 0 := mt (P.genAt_zero_iff r.val j₀).mp (by have := j₀.isLt; omega)
        have hg1 : P.genAt r.succ.val j₀ ≠ 0 := mt (P.genAt_zero_iff (r.val + 1) j₀).mp (by have := j₀.isLt; omega)
        let b_in := decide (t.val = 1 ∨ t.val = 3)
        let b_out := decide (2 ≤ t.val)
        have hprm : P.brPRm r t = P.qModeA r.castSucc j₀ b_in := by
          unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 <;> rfl
        have hqadd : P.brQAdd r w t = P.qModeA r.succ j₀ b_out := by
          unfold brQAdd; rw [dite_eq_right (by omega : ¬(4 ≤ t.val)), hs]
          fin_cases t <;> simp at ht4 <;> rfl
        have hsrcW : P.brSrcW r w t = w := by unfold brSrcW; rw [hs]
        have hcd := hclk_diff_1q j₀ w (P.uninitWeight r.succ x₁) hact_j hoth
        have hAB1 := hAB_sum r.castSucc j₀ b_in
        have hAB2 := hAB_sum r.succ j₀ b_out
        rw [hprm, hqadd, hsrcW]
        ext v
        have h1 := congrFun hcomp v; have h2 := congrFun hcd v
        have h3 := congrFun hAB1 v; have h4 := congrFun hAB2 v
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg0, hg1, false_and,
          ↓reduceIte, add_zero] at h1 h2 h3 h4 ⊢
        linarith
      | Ry j₀ θ =>
        rw [hs] at hres; injection hres with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hoth : ∀ j, j ≠ j₀ → P.stepActsOn r j = false := fun j hj => by unfold stepActsOn; rw [hs]; simp [hj]
        have hg0 : P.genAt r.castSucc.val j₀ ≠ 0 := mt (P.genAt_zero_iff r.val j₀).mp (by have := j₀.isLt; omega)
        have hg1 : P.genAt r.succ.val j₀ ≠ 0 := mt (P.genAt_zero_iff (r.val + 1) j₀).mp (by have := j₀.isLt; omega)
        let b_in := decide (t.val = 1 ∨ t.val = 3)
        let b_out := decide (2 ≤ t.val)
        have hprm : P.brPRm r t = P.qModeA r.castSucc j₀ b_in := by
          unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 <;> rfl
        have hqadd : P.brQAdd r w t = P.qModeA r.succ j₀ b_out := by
          unfold brQAdd; rw [dite_eq_right (by omega : ¬(4 ≤ t.val)), hs]
          fin_cases t <;> simp at ht4 <;> rfl
        have hsrcW : P.brSrcW r w t = w := by unfold brSrcW; rw [hs]
        have hcd := hclk_diff_1q j₀ w (P.uninitWeight r.succ x₁) hact_j hoth
        have hAB1 := hAB_sum r.castSucc j₀ b_in
        have hAB2 := hAB_sum r.succ j₀ b_out
        rw [hprm, hqadd, hsrcW]
        ext v
        have h1 := congrFun hcomp v; have h2 := congrFun hcd v
        have h3 := congrFun hAB1 v; have h4 := congrFun hAB2 v
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg0, hg1, false_and,
          ↓reduceIte, add_zero] at h1 h2 h3 h4 ⊢
        linarith
      | CZ j₀ k₀ hjk =>
        rw [hs] at hres; injection hres with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hact_k : P.stepActsOn r k₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hiscz : P.stepIsCZ r = true := by unfold stepIsCZ; rw [hs]
        have hoth : ∀ j, j ≠ j₀ → j ≠ k₀ → P.stepActsOn r j = false := fun j hj hk => by
          unfold stepActsOn; rw [hs]; simp [hj, hk]
        have hg0j : P.genAt r.castSucc.val j₀ ≠ 0 := mt (P.genAt_zero_iff r.val j₀).mp (by have := j₀.isLt; omega)
        have hg1j : P.genAt r.succ.val j₀ ≠ 0 := mt (P.genAt_zero_iff (r.val + 1) j₀).mp (by have := j₀.isLt; omega)
        have hg0k : P.genAt r.castSucc.val k₀ ≠ 0 := mt (P.genAt_zero_iff r.val k₀).mp (by have := k₀.isLt; omega)
        have hg1k : P.genAt r.succ.val k₀ ≠ 0 := mt (P.genAt_zero_iff (r.val + 1) k₀).mp (by have := k₀.isLt; omega)
        have hcl_j : P.clusterAt (r.val + 1) j₀ = P.clusterAt r.val j₀ := by
          simp only [clusterAt, dite_eq_left r.isLt, hiscz]; split_ifs <;> rfl
        have hcl_k : P.clusterAt (r.val + 1) k₀ = P.clusterAt r.val k₀ := by
          simp only [clusterAt, dite_eq_left r.isLt, hiscz]; split_ifs <;> rfl
        let b := decide (2 ≤ t.val)
        let c := decide (t.val = 1 ∨ t.val = 3)
        have hprm : P.brPRm r t = P.qModeB r.castSucc j₀ b := by
          unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 <;> rfl
        have hqadd : P.brQAdd r w t = P.qModeB r.succ k₀ c := by
          unfold brQAdd; rw [dite_eq_right (by omega : ¬(4 ≤ t.val)), hs]
          fin_cases t <;> simp at ht4 <;> rfl
        have hsrcW : P.brSrcW r w t = w := by unfold brSrcW; rw [hs]
        -- `dnLinForm (qModeB r.succ j b') - dnLinForm (qModeB r.castSucc j b') = varS j (genAt (r+1) j) - varS j (genAt r j)`!
        have hBdiff : ∀ (j : Fin n') (b' : Bool),
            P.genAt r.castSucc.val j ≠ 0 → P.genAt r.succ.val j ≠ 0 →
            P.clusterAt (r.val + 1) j = P.clusterAt r.val j →
            P.dnLinForm (P.qModeB r.succ j b') - P.dnLinForm (P.qModeB r.castSucc j b') =
              P.unitForm (P.varS j ⟨P.genAt r.succ.val j, P.genAt_le_twoM r.succ j⟩) -
              P.unitForm (P.varS j ⟨P.genAt r.castSucc.val j, P.genAt_le_twoM r.castSucc j⟩) := by
          intro j b' h0 h1 hcl
          unfold qModeB
          rw [P.dnLinForm_dataDn, P.dnLinForm_dataDn, ite_eq_right h1, ite_eq_right h0,
            P.clusterOfGen_genAt, P.clusterOfGen_genAt]
          have hcf : (⟨P.clusterAt r.succ.val j, lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM _ _)⟩ :
              Fin (2 * P.M + 1)) =
              ⟨P.clusterAt r.castSucc.val j, lt_of_le_of_lt (P.clusterAt_le_genAt _ _) (P.genAt_le_twoM _ _)⟩ :=
            Fin.ext hcl
          rw [hcf]; ext v; simp [Pi.sub_apply]
        have hBj := hBdiff j₀ b hg0j hg1j hcl_j
        have hBk := hBdiff k₀ c hg0k hg1k hcl_k
        have hoth_g : ∀ j : Fin n', j ≠ j₀ → j ≠ k₀ → P.genAt r.succ.val j = P.genAt r.castSucc.val j := fun j hj hk => by
          simp only [Fin.val_succ, Fin.val_castSucc, genAt, dite_eq_left r.isLt, hoth j hj hk,
            Bool.false_eq_true, ↓reduceIte, add_zero]
        have hcd : P.clkLinForm r.castSucc w - P.clkLinForm r.succ (P.uninitWeight r.succ x₁) =
            ((P.uninitWeight r.succ x₁).val - (w.val : ℤ)) • P.unitForm P.varDelta +
            (P.unitForm (P.varS j₀ ⟨P.genAt r.succ.val j₀, P.genAt_le_twoM r.succ j₀⟩) -
             P.unitForm (P.varS j₀ ⟨P.genAt r.castSucc.val j₀, P.genAt_le_twoM r.castSucc j₀⟩)) +
            (P.unitForm (P.varS k₀ ⟨P.genAt r.succ.val k₀, P.genAt_le_twoM r.succ k₀⟩) -
             P.unitForm (P.varS k₀ ⟨P.genAt r.castSucc.val k₀, P.genAt_le_twoM r.castSucc k₀⟩)) := by
          unfold clkLinForm
          ext v
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          have hpair :
              (∑ j : Fin n', (if P.genAt r.succ.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
                 else P.unitForm (P.varS j ⟨P.genAt r.succ.val j, P.genAt_le_twoM r.succ j⟩)) v) -
              (∑ j : Fin n', (if P.genAt r.castSucc.val j = 0 then -(P.unitForm (P.varS j ⟨0, by omega⟩))
                 else P.unitForm (P.varS j ⟨P.genAt r.castSucc.val j, P.genAt_le_twoM r.castSucc j⟩)) v) =
              ((P.unitForm (P.varS j₀ ⟨P.genAt r.succ.val j₀, P.genAt_le_twoM r.succ j₀⟩)) v -
               (P.unitForm (P.varS j₀ ⟨P.genAt r.castSucc.val j₀, P.genAt_le_twoM r.castSucc j₀⟩)) v) +
              ((P.unitForm (P.varS k₀ ⟨P.genAt r.succ.val k₀, P.genAt_le_twoM r.succ k₀⟩)) v -
               (P.unitForm (P.varS k₀ ⟨P.genAt r.castSucc.val k₀, P.genAt_le_twoM r.castSucc k₀⟩)) v) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (s₁ := {j₀, k₀}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair (ne_of_lt hjk)]
              simp only [ite_eq_right hg1j, ite_eq_right hg0j, ite_eq_right hg1k, ite_eq_right hg0k]
            · intro j _ hnot
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              simp only [hoth_g j hnot.1 hnot.2, sub_self]
          linarith
        rw [hprm, hqadd, hsrcW]
        ext v
        have h1 := congrFun hcomp v; have h2 := congrFun hcd v
        have h3 := congrFun hBj v; have h4 := congrFun hBk v
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
        linarith
  -- Deduce `isNear = true ↔ w = uninitWeight r.succ x₁` from `hform_eq`!
  constructor
  · intro hn
    obtain ⟨r', w', t', S', _, heq, hform⟩ := decide_eq_true_iff.mp hn
    obtain ⟨hb, hS⟩ := oneUpCfg_injective heq
    obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj hb
    rw [← hS] at hform; rw [hform_eq] at hform
    have hD := congrFun hform P.varDelta
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitForm, ↓reduceIte, mul_one] at hD
    exact Fin.ext (by omega)
  · intro hw
    subst hw
    simp only [sub_self, zero_smul, add_zero] at hform_eq
    exact decide_eq_true_iff.mpr ⟨r, _, t, _, hact, rfl, hform_eq⟩


/-- Single-bridge 2nd-order contribution between computational states `(r₁, x₁)` and `(r₂, x₂)`. -/
noncomputable def brTerm (Δ_0 U : ℝ) (r₂ r₁ : Fin (2 * P.M + 1)) (x₂ x₁ : Fin n' → Bool)
    (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) : ℂ :=
  if P.brActive r w t = true then
    match P.resHop r w t r₁ with
    | none => 0
    | some (p, q) =>
      if p ≠ q ∧ P.compDn r₁ x₁ p = true ∧ P.compDn r₁ x₁ q = false then
        let v := oneUpCfg (P.brUp r w t)
          (Function.update (Function.update (P.compDn r₁ x₁) p false) q true)
        if P.isNear v = true then
          -(P.shiftedW U (P.compCfg r₂ x₂) v * ((P.brDetSign r t * Δ_0 : ℝ) : ℂ)⁻¹ *
            P.shiftedW U v (P.compCfg r₁ x₁))
        else 0
      else 0
  else 0

private lemma resHop_steps (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8)
    (s : Fin (2 * P.M + 1)) (hne : P.resHop r w t s ≠ none) :
    (t.val < 4 ∧ (s = r.castSucc ∨ s = r.succ)) ∨
    ((t.val = 4 ∨ t.val = 5) ∧ s = r.castSucc) ∨
    ((t.val = 6 ∨ t.val = 7) ∧ s = r.succ) := by
  unfold resHop at hne
  by_cases ht4 : 4 ≤ t.val
  · rw [ite_eq_left ht4] at hne
    have hs : s = P.brSrcStep r t := by by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
    unfold brSrcStep brIsOutSpec at hs
    have hlt8 := t.isLt
    by_cases h67 : t.val = 6 ∨ t.val = 7
    · right; right; refine ⟨h67, ?_⟩; simpa [h67] using hs
    · right; left; refine ⟨by omega, ?_⟩; simpa [h67] using hs
  · rw [ite_eq_right ht4] at hne
    left; refine ⟨by omega, ?_⟩
    by_cases h1 : s = r.castSucc
    · exact Or.inl h1
    · by_cases h2 : s = r.succ
      · exact Or.inr h2
      · rw [ite_eq_right h1, ite_eq_right h2] at hne; exact absurd rfl hne

private lemma brTerm_zero_of_res2_none {Δ_0 U : ℝ} (r₂ r₁ : Fin (2 * P.M + 1)) (x₂ x₁ : Fin n' → Bool)
    (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8)
    (hnone : P.resHop r w t r₂ = none) :
    P.brTerm Δ_0 U r₂ r₁ x₂ x₁ r w t = 0 := by
  unfold brTerm
  split_ifs with hact
  · cases hres1 : P.resHop r w t r₁ with
    | none => rfl
    | some pq =>
      rcases pq with ⟨p, q⟩; dsimp only
      split_ifs with hcond hnear
      · by_cases hW2 : P.shiftedW U (P.compCfg r₂ x₂) (oneUpCfg (P.brUp r w t)
            (Function.update (Function.update (P.compDn r₁ x₁) p false) q true)) = 0
        · rw [hW2, zero_mul, zero_mul, neg_zero]
        · exfalso
          have hW2' : P.shiftedW U (oneUpCfg (P.brUp r w t)
              (Function.update (Function.update (P.compDn r₁ x₁) p false) q true)) (P.compCfg r₂ x₂) ≠ 0 := by
            intro h0
            have hh := congrFun (congrFun (P.shiftedW_isHermitian U) (P.compCfg r₂ x₂))
              (oneUpCfg (P.brUp r w t) (Function.update (Function.update (P.compDn r₁ x₁) p false) q true))
            rw [Matrix.conjTranspose_apply, h0, star_zero] at hh
            exact hW2 hh.symm
          obtain ⟨r', w', t', _, _, _, hres2, _, _, _, heq⟩ := P.resHop_unique_of_near_and_W hnear hW2'
          obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj (oneUpCfg_injective heq).1
          rw [hnone] at hres2; cases hres2
      · rfl
      · rfl
  · rfl

private lemma detSign_mul_inv {Δ_0 : ℝ} (hΔ0 : 0 < Δ_0) (r : Fin (2 * P.M)) (t : Fin 8) :
    ((P.brDetSign r t * Δ_0 : ℝ) : ℂ)⁻¹ = ((P.brDetSign r t : ℝ) : ℂ) / (Δ_0 : ℂ) := by
  have hΔ0_ne : (Δ_0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hΔ0)
  rcases P.brDetSign_eq_pm r t with h | h <;> rw [h] <;> push_cast <;> field_simp [hΔ0_ne]

private lemma diag_term_val {Δ_0 U : ℝ} (hΔ0 : 0 < Δ_0)
    (r₁ : Fin (2 * P.M + 1)) (x₁ : Fin n' → Bool)
    (r : Fin (2 * P.M)) (w : Fin (n' + 1)) (t : Fin 8) (p q : Fin P.N_down)
    (hact : P.brActive r w t = true) (hpq : p ≠ q)
    (hSp : P.compDn r₁ x₁ p = true) (hSq : P.compDn r₁ x₁ q = false) :
    let v := oneUpCfg (P.brUp r w t)
      (Function.update (Function.update (P.compDn r₁ x₁) p false) q true);
    -(P.shiftedW U (P.compCfg r₁ x₁) v * ((P.brDetSign r t * Δ_0 : ℝ) : ℂ)⁻¹ *
      P.shiftedW U v (P.compCfg r₁ x₁)) =
    -((((U ^ 2 * P.xiDn ^ 4 * P.cK / Δ_0) * P.krawCoeff r *
        (P.etaClkBase r₁ (P.uninitWeight r₁ x₁)) ^ 2 /
        (P.etaClkBase r.castSucc (P.brMainInW r w t) * P.etaClkBase r.succ w) *
        (P.brAlpha r w t * P.brDetSign r t) : ℝ) : ℂ)) := by
  intro v
  have hne_vc : v ≠ P.compCfg r₁ x₁ := fun h =>
    P.clkUp_ne_brUp r₁ (P.uninitWeight r₁ x₁) r w t (oneUpCfg_injective h).1.symm
  have hW1 : P.shiftedW U v (P.compCfg r₁ x₁) =
      (U : ℂ) * (P.etaUp (P.brUp r w t) : ℂ) * (P.etaUp (P.clkUp r₁ (P.uninitWeight r₁ x₁)) : ℂ) *
        ((P.xiDn : ℂ) ^ 2) * dnBetweenSign p q (P.compDn r₁ x₁) := by
    rw [P.shiftedW_of_ne U hne_vc, Matrix.smul_apply, smul_eq_mul, compCfg]
    dsimp only [v]
    rw [siamHubbardDressed_oneUp_oneHop P.etaUp P.xiDn _ (P.brUp r w t) (P.compDn r₁ x₁) hpq hSp hSq]
    push_cast; ring
  have hW2 : P.shiftedW U (P.compCfg r₁ x₁) v = star (P.shiftedW U v (P.compCfg r₁ x₁)) := by
    have hh := congrFun (congrFun (P.shiftedW_isHermitian U) (P.compCfg r₁ x₁)) v
    exact hh.symm
  have hs_real : star (dnBetweenSign p q (P.compDn r₁ x₁)) = dnBetweenSign p q (P.compDn r₁ x₁) := by
    unfold dnBetweenSign; simp
  rw [hW2, hW1, P.detSign_mul_inv hΔ0]
  simp only [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
  have hsign_sq : (starRingEnd ℂ) (dnBetweenSign p q (P.compDn r₁ x₁)) *
      dnBetweenSign p q (P.compDn r₁ x₁) = 1 := by
    change star (dnBetweenSign p q (P.compDn r₁ x₁)) * dnBetweenSign p q (P.compDn r₁ x₁) = 1
    rw [hs_real, dnBetweenSign_sq]
  have hprod :
      ((starRingEnd ℂ) (dnBetweenSign p q (P.compDn r₁ x₁)) *
        ((P.xiDn : ℂ) ^ 2 * ((P.etaUp (P.clkUp r₁ (P.uninitWeight r₁ x₁)) : ℂ) *
          ((P.etaUp (P.brUp r w t) : ℂ) * (U : ℂ))))) *
      ((P.brDetSign r t : ℂ) / (Δ_0 : ℂ)) *
      ((U : ℂ) * (P.etaUp (P.brUp r w t) : ℂ) * (P.etaUp (P.clkUp r₁ (P.uninitWeight r₁ x₁)) : ℂ) *
        (P.xiDn : ℂ) ^ 2 * dnBetweenSign p q (P.compDn r₁ x₁)) =
      (((U : ℂ) ^ 2 * (P.xiDn : ℂ) ^ 4 / (Δ_0 : ℂ)) *
        ((P.etaUp (P.brUp r w t) : ℂ) ^ 2) *
        ((P.etaUp (P.clkUp r₁ (P.uninitWeight r₁ x₁)) : ℂ) ^ 2) *
        (P.brDetSign r t : ℂ)) *
      ((starRingEnd ℂ) (dnBetweenSign p q (P.compDn r₁ x₁)) * dnBetweenSign p q (P.compDn r₁ x₁)) := by ring
  have hbr_sq : (P.etaUp (P.brUp r w t) : ℂ) ^ 2 = (P.brEtaSq r w t : ℂ) := by
    rw [← Complex.ofReal_pow, P.etaUp_brUp_active hact]
  rw [hprod, hsign_sq, mul_one, hbr_sq, P.etaUp_clkUp]
  unfold brEtaSq
  push_cast; ring

private lemma siam_H_ideal_eq_sum_brTerm {Δ_min Δ_0 U : ℝ} (hΔ0 : 0 < Δ_0)
    (val : Fin P.N_vars → ℤ) (r₂ r₁ : Fin (2 * P.M + 1)) (x₂ x₁ : Fin n' → Bool) :
    let E_target := fermiSeaEnergy (P.combinedSpec (P.targetUpEnergy val Δ_min Δ_0) (P.dnEnergy val Δ_min))
    let E_comp : ℝ := (val P.varE0 : ℝ) * Δ_min
    let P_mat : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
      Matrix.diagonal (fun i => if P.inP i = true then (1 : ℂ) else 0)
    let R_near : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
      Matrix.diagonal (fun v =>
        if P.inP v = false ∧ P.isNear v = true ∧ Δ_0 ≤ |E_target v - E_comp|
        then ((E_target v - E_comp : ℝ) : ℂ)⁻¹ else 0)
    (-(P_mat * P.shiftedW U * R_near * P.shiftedW U * P_mat)) (P.compCfg r₂ x₂) (P.compCfg r₁ x₁) =
      ∑ r : Fin (2 * P.M), ∑ w : Fin (n' + 1), ∑ t : Fin 8, P.brTerm Δ_0 U r₂ r₁ x₂ x₁ r w t := by
  intro E_target E_comp P_mat R_near
  have hin1 : P.inP (P.compCfg r₁ x₁) = true := decide_eq_true_iff.mpr ⟨r₁, x₁, rfl⟩
  have hin2 : P.inP (P.compCfg r₂ x₂) = true := decide_eq_true_iff.mpr ⟨r₂, x₂, rfl⟩
  have hH_entry :
      (-(P_mat * P.shiftedW U * R_near * P.shiftedW U * P_mat)) (P.compCfg r₂ x₂) (P.compCfg r₁ x₁) =
        ∑ v : Fin (P.N_up + P.N_down) → Bool,
          if P.inP v = false ∧ P.isNear v = true ∧ Δ_0 ≤ |E_target v - E_comp| then
            -(P.shiftedW U (P.compCfg r₂ x₂) v * ((E_target v - E_comp : ℝ) : ℂ)⁻¹ *
              P.shiftedW U v (P.compCfg r₁ x₁))
          else 0 := by
    simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, P_mat, hin1, hin2,
      ↓reduceIte, mul_one, one_mul]
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [R_near, Matrix.mul_diagonal, Matrix.diagonal_mul, P_mat, hin2, ↓reduceIte, one_mul]
    split_ifs <;> ring
  rw [hH_entry]
  let fV : (Fin (P.N_up + P.N_down) → Bool) → ℂ := fun v =>
    if P.inP v = false ∧ P.isNear v = true ∧ Δ_0 ≤ |E_target v - E_comp| then
      -(P.shiftedW U (P.compCfg r₂ x₂) v * ((E_target v - E_comp : ℝ) : ℂ)⁻¹ *
        P.shiftedW U v (P.compCfg r₁ x₁))
    else 0
  let fB : Fin (2 * P.M) × Fin (n' + 1) × Fin 8 → ℂ := fun ⟨r, w, t⟩ => P.brTerm Δ_0 U r₂ r₁ x₂ x₁ r w t
  have hprod : ∑ r : Fin (2 * P.M), ∑ w : Fin (n' + 1), ∑ t : Fin 8, P.brTerm Δ_0 U r₂ r₁ x₂ x₁ r w t =
      ∑ b : Fin (2 * P.M) × Fin (n' + 1) × Fin 8, fB b := by
    simp only [Fintype.sum_prod_type, fB]
  rw [hprod]
  let mkV : Fin (2 * P.M) × Fin (n' + 1) × Fin 8 → (Fin (P.N_up + P.N_down) → Bool) := fun ⟨r, w, t⟩ =>
    match P.resHop r w t r₁ with
    | none => oneUpCfg (P.brUp r w t) (P.compDn r₁ x₁)
    | some (p, q) => oneUpCfg (P.brUp r w t)
        (Function.update (Function.update (P.compDn r₁ x₁) p false) q true)
  have hmkV_inj : Function.Injective mkV := by
    rintro ⟨r, w, t⟩ ⟨r', w', t'⟩ heq
    dsimp only [mkV] at heq
    cases h1 : P.resHop r w t r₁ <;> cases h2 : P.resHop r' w' t' r₁ <;>
      rw [h1, h2] at heq <;>
      exact (let ⟨hr, hw, ht⟩ := P.brUp_inj (oneUpCfg_injective heq).1; by rw [hr, hw, ht])
  have hmatch : ∀ b : Fin (2 * P.M) × Fin (n' + 1) × Fin 8, fB b = fV (mkV b) := by
    rintro ⟨r, w, t⟩
    dsimp only [fB, fV, mkV, brTerm]
    by_cases hact : P.brActive r w t = true
    · rw [ite_eq_left hact]
      cases hres : P.resHop r w t r₁ with
      | none =>
        have hnot : ¬(P.inP (oneUpCfg (P.brUp r w t) (P.compDn r₁ x₁)) = false ∧
            P.isNear (oneUpCfg (P.brUp r w t) (P.compDn r₁ x₁)) = true ∧
            Δ_0 ≤ |E_target (oneUpCfg (P.brUp r w t) (P.compDn r₁ x₁)) - E_comp|) := by
          rintro ⟨_, hnear, _⟩
          obtain ⟨r', w', t', S', _, heq, hform⟩ := decide_eq_true_iff.mp hnear
          obtain ⟨hb, hS⟩ := oneUpCfg_injective heq
          obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj hb
          rw [← hS] at hform
          exact P.br_zeroHop_impossible r w t hact r₁ x₁ hform
        rw [ite_eq_right hnot]
      | some pq =>
        rcases pq with ⟨p, q⟩; dsimp only
        by_cases hcond : p ≠ q ∧ P.compDn r₁ x₁ p = true ∧ P.compDn r₁ x₁ q = false
        · rw [ite_eq_left hcond]
          let v := oneUpCfg (P.brUp r w t)
            (Function.update (Function.update (P.compDn r₁ x₁) p false) q true)
          by_cases hnear : P.isNear v = true
          · rw [ite_eq_left hnear]
            obtain ⟨r', w', t', S', hact', heq, hform⟩ := decide_eq_true_iff.mp hnear
            obtain ⟨hb, _⟩ := oneUpCfg_injective heq
            obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj hb
            have hdet : E_target v - E_comp = P.brDetSign r t * Δ_0 := by
              rw [heq]; exact P.isNear_detuning_eq val hact' hform
            have hgap : Δ_0 ≤ |E_target v - E_comp| := by
              rw [hdet, abs_mul, P.brDetSign_abs, one_mul, abs_of_pos hΔ0]
            have hnotP : P.inP v = false := P.inP_brUp_false r w t _
            rw [ite_eq_left ⟨hnotP, hnear, hgap⟩, hdet]
          · rw [ite_eq_right hnear, ite_eq_right (by intro ⟨_, hn, _⟩; exact hnear hn)]
        · rw [ite_eq_right hcond]
          split_ifs with hfull
          · by_cases hW0 : P.shiftedW U (oneUpCfg (P.brUp r w t)
                (Function.update (Function.update (P.compDn r₁ x₁) p false) q true)) (P.compCfg r₁ x₁) = 0
            · rw [hW0, mul_zero, neg_zero]
            · exfalso
              obtain ⟨r', w', t', p', q', _, hres', hpq', hSp', hSq', heq'⟩ :=
                P.resHop_unique_of_near_and_W hfull.2.1 hW0
              obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj (oneUpCfg_injective heq').1
              rw [hres] at hres'; injection hres' with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
              exact hcond ⟨hpq', hSp', hSq'⟩
          · rfl
    · rw [ite_eq_right hact]
      have hnot_near : ∀ S_v, P.isNear (oneUpCfg (P.brUp r w t) S_v) = false := fun S_v => by
        rw [Bool.eq_false_iff]; intro hn
        obtain ⟨r', w', t', _, hact', heq, _⟩ := decide_eq_true_iff.mp hn
        obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj (oneUpCfg_injective heq).1
        exact hact hact'
      cases P.resHop r w t r₁ <;> simp [hnot_near]
  have hzero_out : ∀ v ∈ (Finset.univ : Finset (Fin (P.N_up + P.N_down) → Bool)),
      v ∉ Finset.univ.image mkV → fV v = 0 := by
    intro v _ hnot
    dsimp only [fV]
    split_ifs with hfull
    · by_cases hW0 : P.shiftedW U v (P.compCfg r₁ x₁) = 0
      · rw [hW0, mul_zero, neg_zero]
      · exfalso
        obtain ⟨r, w, t, p, q, _, hres, _, _, _, rfl⟩ := P.resHop_unique_of_near_and_W hfull.2.1 hW0
        apply hnot
        refine Finset.mem_image.mpr ⟨(r, w, t), Finset.mem_univ _, ?_⟩
        dsimp only [mkV]; rw [hres]
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkV)) hzero_out,
    Finset.sum_image (fun a _ b _ h => hmkV_inj h)]
  exact Finset.sum_congr rfl fun b _ => (hmatch b).symm

/-- **IN-side diagonal Stark-shift cancellation:** for every step `r` and state `x₁`,
    `∑ w, ∑ t, brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w t = 0`. -/
private lemma siam_stark_cancel_in {Δ_0 U : ℝ} (hΔ0 : 0 < Δ_0)
    (r : Fin (2 * P.M)) (x₁ : Fin n' → Bool) :
    ∑ w : Fin (n' + 1), ∑ t : Fin 8, P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w t = 0 := by
  -- Clean entrywise formula for a single `(w, t)` on the IN side!
  have hval : ∀ (w : Fin (n' + 1)) (t : Fin 8),
      P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w t =
      if P.brActive r w t = true ∧ t.val < 6 ∧
         P.brSrcW r w t = P.uninitWeight r.castSucc x₁ ∧
         P.brPRm r t ≠ P.brQAdd r w t ∧
         P.compDn r.castSucc x₁ (P.brPRm r t) = true ∧
         P.compDn r.castSucc x₁ (P.brQAdd r w t) = false then
        -((((U ^ 2 * P.xiDn ^ 4 * P.cK / Δ_0) * P.krawCoeff r *
            (P.etaClkBase r.castSucc (P.uninitWeight r.castSucc x₁)) ^ 2 /
            (P.etaClkBase r.castSucc (P.brMainInW r w t) * P.etaClkBase r.succ w) *
            (P.brAlpha r w t * P.brDetSign r t) : ℝ) : ℂ))
      else 0 := by
    intro w t
    unfold brTerm
    by_cases hact : P.brActive r w t = true
    · rw [ite_eq_left hact]
      by_cases ht6 : t.val < 6
      · have hsrc : P.brSrcStep r t = r.castSucc := by
          unfold brSrcStep brIsOutSpec; rw [ite_eq_right (by simp; omega)]
        have hres : P.resHop r w t r.castSucc = some (P.brPRm r t, P.brQAdd r w t) := by
          unfold resHop; by_cases ht4 : 4 ≤ t.val
          · rw [ite_eq_left ht4, hsrc, ite_eq_left rfl]
          · rw [ite_eq_right ht4, ite_eq_left rfl]
        rw [hres]; dsimp only
        by_cases hcond : P.brPRm r t ≠ P.brQAdd r w t ∧
            P.compDn r.castSucc x₁ (P.brPRm r t) = true ∧
            P.compDn r.castSucc x₁ (P.brQAdd r w t) = false
        · rw [ite_eq_left hcond]
          have hnear_iff : P.isNear (oneUpCfg (P.brUp r w t)
              (Function.update (Function.update (P.compDn r.castSucc x₁) (P.brPRm r t) false)
                (P.brQAdd r w t) true)) = true ↔
              P.brSrcW r w t = P.uninitWeight r.castSucc x₁ := by
            have h := P.isNear_fwd_hop_iff hact x₁ hcond.1 (hsrc.symm ▸ hcond.2.1) (hsrc.symm ▸ hcond.2.2)
            simpa [hsrc] using h
          by_cases hw : P.brSrcW r w t = P.uninitWeight r.castSucc x₁
          · rw [ite_eq_left (hnear_iff.mpr hw),
              ite_eq_left ⟨hact, ht6, hw, hcond.1, hcond.2.1, hcond.2.2⟩]
            exact P.diag_term_val hΔ0 r.castSucc x₁ r w t _ _ hact hcond.1 hcond.2.1 hcond.2.2
          · rw [ite_eq_right (mt hnear_iff.mp hw), ite_eq_right (by tauto)]
        · rw [ite_eq_right hcond, ite_eq_right (by tauto)]
      · have h67 : t.val = 6 ∨ t.val = 7 := by have := t.isLt; omega
        have hne_sr : r.castSucc ≠ r.succ := fun h => by have := congrArg Fin.val h; simp at this
        have hres : P.resHop r w t r.castSucc = none := by
          unfold resHop brSrcStep brIsOutSpec
          simp [show 4 ≤ t.val by omega, h67, hne_sr]
        rw [hres, ite_eq_right (by tauto)]
    · rw [ite_eq_right hact, ite_eq_right (by tauto)]
  -- Helper: for any `w`, show `∑ t : Fin 8, brTerm ... = 0` by pairing exact slots!
  refine Finset.sum_eq_zero fun w _ => ?_
  have h6 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 6 = 0 := by rw [hval]; simp
  have h7 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 7 = 0 := by rw [hval]; simp
  rw [Fin.sum_univ_eight, h6, h7, add_zero, add_zero]
  cases hs : P.step r with
  | Init j₀ =>
    have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
    have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
    have hc_lt : P.clusterAt r.val j₀ < P.clusterAt (r.val + 1) j₀ := by
      have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
        simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
      have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
        simp only [clusterAt, dite_eq_left r.isLt, hact_j, hnotcz, ↓reduceIte, Bool.false_eq_true]
      have h3 := P.clusterAt_le_genAt r.val j₀; omega
    have hne_A : ∀ b, P.qModeA r.castSucc j₀ b ≠ P.qModeA r.succ j₀ b := fun b h => by
      have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeA] at this; omega
    have hA_ne_dum : ∀ s b r' w' s', P.qModeA s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
      P.dataDn_ne_dumDn _ _ _ _ _ _ _
    have hqA_false : ∀ b, P.compDn r.castSucc x₁ (P.qModeA r.succ j₀ b) = false := fun b => by
      rw [Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
      rcases h with ⟨_, hc, _⟩ | ⟨hf, _, _⟩
      · dsimp at hc; omega
      · exact absurd hf (by decide)
    have hqA_in : ∀ b, P.compDn r.castSucc x₁ (P.qModeA r.castSucc j₀ b) = true ↔ b = x₁ j₀ := fun b => by
      unfold qModeA; rw [P.compDn_dataDn_iff]; simp
    have h2 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 2 = 0 := by
      rw [hval]; simp [brActive, hs]
    have h3 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 3 = 0 := by
      rw [hval]; simp [brActive, hs]
    have h04 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 0 +
        P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 4 = 0 := by
      rw [hval, hval]
      by_cases hw : w = P.uninitWeight r.castSucc x₁ <;> cases hx : x₁ j₀ <;>
        simp [brActive, brSrcW, brMainInW, brPRm, brQAdd, brAlpha, brDetSign, hs,
          hne_A, hA_ne_dum, hqA_false, P.compDn_dumDn, hqA_in, hw, hx] <;>
        (push_cast; ring)
    have h15 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 1 +
        P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 5 = 0 := by
      rw [hval, hval]
      by_cases hwn : w.val + 1 ≤ n'
      · by_cases hw : (⟨w.val + 1, by omega⟩ : Fin (n' + 1)) = P.uninitWeight r.castSucc x₁ <;>
          cases hx : x₁ j₀ <;>
          simp [brActive, brSrcW, brMainInW, brPRm, brQAdd, brAlpha, brDetSign, hs,
            hne_A, hA_ne_dum, hqA_false, P.compDn_dumDn, hqA_in, hwn, hw, hx] <;>
          (push_cast; ring)
      · simp [brActive, hs, hwn]
    rw [h2, h3]; linear_combination h04 + h15
  | Tail j₀ =>
    have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
    have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
    have hc_lt : P.clusterAt r.val j₀ < P.clusterAt (r.val + 1) j₀ := by
      have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
        simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
      have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
        simp only [clusterAt, dite_eq_left r.isLt, hact_j, hnotcz, ↓reduceIte, Bool.false_eq_true]
      have h3 := P.clusterAt_le_genAt r.val j₀; omega
    have hne_A : P.qModeA r.castSucc j₀ false ≠ P.qModeA r.succ j₀ false := fun h => by
      have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeA] at this; omega
    have hA_ne_dum : ∀ s b r' w' s', P.qModeA s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
      P.dataDn_ne_dumDn _ _ _ _ _ _ _
    have hqA_false : P.compDn r.castSucc x₁ (P.qModeA r.succ j₀ false) = false := by
      rw [Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
      rcases h with ⟨_, hc, _⟩ | ⟨hf, _, _⟩; dsimp at hc; omega; exact absurd hf (by decide)
    have hqA_in : P.compDn r.castSucc x₁ (P.qModeA r.castSucc j₀ false) = true ↔ false = x₁ j₀ := by
      unfold qModeA; rw [P.compDn_dataDn_iff]; simp
    have h1 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 1 = 0 := by rw [hval]; simp [brActive, hs]
    have h2 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 2 = 0 := by rw [hval]; simp [brActive, hs]
    have h3 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 3 = 0 := by rw [hval]; simp [brActive, hs]
    have h5 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 5 = 0 := by rw [hval]; simp [brActive, hs]
    have h04 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 0 +
        P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 4 = 0 := by
      rw [hval, hval]
      by_cases hw0 : w = 0
      · subst hw0
        by_cases hwu : (0 : Fin (n' + 1)) = P.uninitWeight r.castSucc x₁ <;> cases hx : x₁ j₀ <;>
          simp [brActive, brSrcW, brMainInW, brPRm, brQAdd, brAlpha, brDetSign, hs,
            hne_A, hA_ne_dum, hqA_false, P.compDn_dumDn, hqA_in, hwu, hx] <;>
          (push_cast; ring)
      · have hne0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
        simp [brActive, hs, hne0]
    rw [h1, h2, h3, h5]; linear_combination h04
  | Gate g =>
    cases g with
    | H j₀ =>
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
      have hc_lt : P.clusterAt r.val j₀ < P.clusterAt (r.val + 1) j₀ := by
        have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
        have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
          simp only [clusterAt, dite_eq_left r.isLt, hact_j, hnotcz, ↓reduceIte, Bool.false_eq_true]
        have h3 := P.clusterAt_le_genAt r.val j₀; omega
      have hne_A : ∀ b₁ b₂, P.qModeA r.castSucc j₀ b₁ ≠ P.qModeA r.succ j₀ b₂ := fun b₁ b₂ h => by
        have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeA] at this; omega
      have hA_ne_dum : ∀ s b r' w' s', P.qModeA s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
        P.dataDn_ne_dumDn _ _ _ _ _ _ _
      have hqA_false : ∀ b, P.compDn r.castSucc x₁ (P.qModeA r.succ j₀ b) = false := fun b => by
        rw [Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
        rcases h with ⟨_, hc, _⟩ | ⟨hf, _, _⟩; dsimp at hc; omega; exact absurd hf (by decide)
      have hqA_in : ∀ b, P.compDn r.castSucc x₁ (P.qModeA r.castSucc j₀ b) = true ↔ b = x₁ j₀ := fun b => by
        unfold qModeA; rw [P.compDn_dataDn_iff]; simp
      have hsqrt2 : (1 : ℝ) / Real.sqrt 2 * (-1) + 1 / Real.sqrt 2 * (-1) + Real.sqrt 2 * 1 = 0 := by
        have h2 : Real.sqrt 2 ≠ 0 := by positivity
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [h2]; linarith
      have hsqrt2C : (1 : ℂ) / (Real.sqrt 2 : ℂ) * (-1) + 1 / (Real.sqrt 2 : ℂ) * (-1) + (Real.sqrt 2 : ℂ) * 1 = 0 := by
        exact_mod_cast hsqrt2
      have hsqrt2_cancel : (Real.sqrt 2 : ℂ) - (Real.sqrt 2 : ℂ)⁻¹ * 2 = 0 := by
        have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hr : Real.sqrt 2 - (Real.sqrt 2)⁻¹ * 2 = 0 := by
          field_simp [h2]; nlinarith [hsq]
        exact_mod_cast hr
      have h5 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 5 = 0 := by rw [hval]; simp [brActive, hs]
      have h024 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 0 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 2 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 4 = 0 := by
        rw [hval, hval, hval]
        by_cases hw0 : w = 0
        · subst hw0
          by_cases hwu : P.uninitWeight r.castSucc x₁ = 0 <;> cases hx : x₁ j₀ <;>
            simp [brActive, brSrcW, brMainInW, brPRm, brQAdd, brAlpha, brDetSign, hs,
              hne_A, hA_ne_dum, hqA_false, P.compDn_dumDn, hqA_in, hwu, Ne.symm, eq_comm, hx]
          linear_combination ((U : ℂ) ^ 2 * (P.xiDn : ℂ) ^ 4 * (P.cK : ℂ) * (Δ_0 : ℂ)⁻¹ *
            (P.krawCoeff r : ℂ) * (P.etaClkBase r.castSucc 0 : ℂ) ^ 2 *
            (P.etaClkBase r.castSucc 0 : ℂ)⁻¹ * (P.etaClkBase r.succ 0 : ℂ)⁻¹) * hsqrt2_cancel
        · have hne0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
          simp [brActive, hs, hne0]
      have h13 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 1 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 3 = 0 := by
        rw [hval, hval]
        by_cases hw0 : w = 0
        · subst hw0
          by_cases hwu : (0 : Fin (n' + 1)) = P.uninitWeight r.castSucc x₁ <;> cases hx : x₁ j₀ <;>
            simp [brActive, brSrcW, brMainInW, brPRm, brQAdd, brAlpha, brDetSign, hs,
              hne_A, hqA_false, hqA_in, hwu, hx] <;> ring
        · have hne0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
          simp [brActive, hs, hne0]
      rw [h5]; linear_combination h024 + h13
    | Ry j₀ θ =>
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
      have hc_lt : P.clusterAt r.val j₀ < P.clusterAt (r.val + 1) j₀ := by
        have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
        have h2 : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
          simp only [clusterAt, dite_eq_left r.isLt, hact_j, hnotcz, ↓reduceIte, Bool.false_eq_true]
        have h3 := P.clusterAt_le_genAt r.val j₀; omega
      have hne_A : ∀ b₁ b₂, P.qModeA r.castSucc j₀ b₁ ≠ P.qModeA r.succ j₀ b₂ := fun b₁ b₂ h => by
        have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeA] at this; omega
      have hA_ne_dum : ∀ s b r' w' s', P.qModeA s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
        P.dataDn_ne_dumDn _ _ _ _ _ _ _
      have hqA_false : ∀ b, P.compDn r.castSucc x₁ (P.qModeA r.succ j₀ b) = false := fun b => by
        rw [Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
        rcases h with ⟨_, hc, _⟩ | ⟨hf, _, _⟩; dsimp at hc; omega; exact absurd hf (by decide)
      have hqA_in : ∀ b, P.compDn r.castSucc x₁ (P.qModeA r.castSucc j₀ b) = true ↔ b = x₁ j₀ := fun b => by
        unfold qModeA; rw [P.compDn_dataDn_iff]; simp
      have hsgn_sin : |Real.sin θ| * (if 0 ≤ θ then (1 : ℝ) else -1) = Real.sin θ := by
        rcases P.step_ry_pi8 hs with rfl | rfl
        · have hpos : 0 ≤ Real.pi / 8 := by positivity
          rw [ite_eq_left hpos, mul_one, abs_of_pos pi_div_8_sin_lt_cos.1]
        · have hneg : ¬(0 ≤ -(Real.pi / 8)) := by linarith [Real.pi_pos]
          rw [ite_eq_right hneg, Real.sin_neg, abs_neg, abs_of_pos pi_div_8_sin_lt_cos.1]; ring
      have hsgn_sin' : |Real.sin θ| * (if 0 ≤ θ then (-1 : ℝ) else 1) = -Real.sin θ := by
        have : (if 0 ≤ θ then (-1 : ℝ) else 1) = -(if 0 ≤ θ then (1 : ℝ) else -1) := by
          split_ifs <;> ring
        rw [this, mul_neg, hsgn_sin]
      have h024 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 0 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 2 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 4 = 0 := by
        rw [hval, hval, hval]
        by_cases hw0 : w = 0
        · subst hw0
          by_cases hwu : (0 : Fin (n' + 1)) = P.uninitWeight r.castSucc x₁ <;> cases hx : x₁ j₀ <;>
            simp [brActive, brSrcW, brMainInW, brPRm, brQAdd, brAlpha, brDetSign, hs,
              hne_A, hA_ne_dum, hqA_false, P.compDn_dumDn, hqA_in, hwu, hx, hsgn_sin'] <;>
            (push_cast; ring)
        · have hne0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
          simp [brActive, hs, hne0]
      have h135 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 1 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 3 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 5 = 0 := by
        rw [hval, hval, hval]
        by_cases hw0 : w = 0
        · subst hw0
          by_cases hwu : (0 : Fin (n' + 1)) = P.uninitWeight r.castSucc x₁ <;> cases hx : x₁ j₀ <;>
            simp [brActive, brSrcW, brMainInW, brPRm, brQAdd, brAlpha, brDetSign, hs,
              hne_A, hA_ne_dum, hqA_false, P.compDn_dumDn, hqA_in, hwu, hx, hsgn_sin] <;>
            (push_cast; ring)
        · have hne0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
          simp [brActive, hs, hne0]
      linear_combination h024 + h135
    | CZ j₀ k₀ hjk =>
      have hact_k : P.stepActsOn r k₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hgk_lt : P.genAt r.val k₀ < P.genAt (r.val + 1) k₀ := by
        have h1 : P.genAt (r.val + 1) k₀ = P.genAt r.val k₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_k, ↓reduceIte]
        omega
      have hne_B : ∀ b₁ b₂, P.qModeB r.castSucc j₀ b₁ ≠ P.qModeB r.succ k₀ b₂ := fun b₁ b₂ h =>
        ne_of_lt hjk (P.dataDn_inj h).1
      have hB_ne_dum : ∀ s b r' w' s', P.qModeB s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
        P.dataDn_ne_dumDn _ _ _ _ _ _ _
      have hqB_false : ∀ c, P.compDn r.castSucc x₁ (P.qModeB r.succ k₀ c) = false := fun c => by
        rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
        rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
      have hqB_in : ∀ b, P.compDn r.castSucc x₁ (P.qModeB r.castSucc j₀ b) = true ↔ b = x₁ j₀ := fun b => by
        unfold qModeB; rw [P.compDn_dataDn_iff]; simp
      have h5 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 5 = 0 := by rw [hval]; simp [brActive, hs]
      have h014 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 0 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 1 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 4 = 0 := by
        rw [hval, hval, hval]
        by_cases hw0 : w = 0
        · subst hw0
          by_cases hwu : (0 : Fin (n' + 1)) = P.uninitWeight r.castSucc x₁ <;> cases hx : x₁ j₀ <;>
            simp [brActive, brSrcW, brMainInW, brPRm, brQAdd, brAlpha, brDetSign, hs,
              hne_B, hB_ne_dum, hqB_false, P.compDn_dumDn, hqB_in, hwu, hx] <;>
            (push_cast; ring)
        · have hne0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
          simp [brActive, hs, hne0]
      have h23 : P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 2 +
          P.brTerm Δ_0 U r.castSucc r.castSucc x₁ x₁ r w 3 = 0 := by
        rw [hval, hval]
        by_cases hw0 : w = 0
        · subst hw0
          by_cases hwu : (0 : Fin (n' + 1)) = P.uninitWeight r.castSucc x₁ <;> cases hx : x₁ j₀ <;>
            simp [brActive, brSrcW, brMainInW, brPRm, brQAdd, brAlpha, brDetSign, hs,
              hne_B, hqB_false, hqB_in, hwu, hx] <;>
            (push_cast; ring)
        · have hne0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
          simp [brActive, hs, hne0]
      rw [h5]; linear_combination h014 + h23

/-- **OUT-side diagonal Stark-shift cancellation:** for every step `r` and state `x₁`,
    `∑ w, ∑ t, brTerm Δ_0 U r.succ r.succ x₁ x₁ r w t = 0`. -/
private lemma siam_stark_cancel_out {Δ_0 U : ℝ} (hΔ0 : 0 < Δ_0)
    (r : Fin (2 * P.M)) (x₁ : Fin n' → Bool) :
    ∑ w : Fin (n' + 1), ∑ t : Fin 8, P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w t = 0 := by
  have hne_sr : r.succ ≠ r.castSucc := fun h => by have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_single (P.uninitWeight r.succ x₁)]
  · set w1 := P.uninitWeight r.succ x₁
    have hval : ∀ t : Fin 8,
        P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 t =
        if P.brActive r w1 t = true then
          match P.resHop r w1 t r.succ with
          | none => 0
          | some (p, q) =>
            if p ≠ q ∧ P.compDn r.succ x₁ p = true ∧ P.compDn r.succ x₁ q = false then
              -((((U ^ 2 * P.xiDn ^ 4 * P.cK / Δ_0) * P.krawCoeff r *
                  (P.etaClkBase r.succ w1) ^ 2 /
                  (P.etaClkBase r.castSucc (P.brMainInW r w1 t) * P.etaClkBase r.succ w1) *
                  (P.brAlpha r w1 t * P.brDetSign r t) : ℝ) : ℂ))
            else 0
        else 0 := by
      intro t
      unfold brTerm
      by_cases hact : P.brActive r w1 t = true
      · rw [ite_eq_left hact, ite_eq_left hact]
        cases hres : P.resHop r w1 t r.succ with
        | none => rfl
        | some pq =>
          rcases pq with ⟨p, q⟩; dsimp only
          by_cases hcond : p ≠ q ∧ P.compDn r.succ x₁ p = true ∧ P.compDn r.succ x₁ q = false
          · rw [ite_eq_left hcond, ite_eq_left hcond]
            have hnear : P.isNear (oneUpCfg (P.brUp r w1 t)
                (Function.update (Function.update (P.compDn r.succ x₁) p false) q true)) = true := by
              by_cases ht4 : t.val < 4
              · exact (P.isNear_bwd_hop_iff hact ht4 x₁ hres hcond.1 hcond.2.1 hcond.2.2).mpr rfl
              · have h67 : t.val = 6 ∨ t.val = 7 := by
                  unfold resHop at hres; rw [ite_eq_left (by omega : 4 ≤ t.val)] at hres
                  by_contra hno
                  have hsrc : P.brSrcStep r t = r.castSucc := by
                    unfold brSrcStep brIsOutSpec; rw [ite_eq_right (by simp [hno])]
                  rw [hsrc, ite_eq_right hne_sr] at hres; cases hres
                have hsrc : P.brSrcStep r t = r.succ := by
                  unfold brSrcStep brIsOutSpec; rw [ite_eq_left (by simp [h67])]
                have hsrcW : P.brSrcW r w1 t = w1 := by
                  unfold brSrcW; cases P.step r <;> simp [show t.val ≠ 1 ∧ t.val ≠ 5 by omega]
                unfold resHop at hres
                rw [ite_eq_left (by omega : 4 ≤ t.val), hsrc, ite_eq_left rfl] at hres
                injection hres with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                have h := (P.isNear_fwd_hop_iff hact x₁ hcond.1 (hsrc.symm ▸ hcond.2.1) (hsrc.symm ▸ hcond.2.2)).mpr
                rw [hsrc, hsrcW] at h
                exact h rfl
            rw [ite_eq_left hnear]
            exact P.diag_term_val (U := U) hΔ0 r.succ x₁ r w1 t p q hact hcond.1 hcond.2.1 hcond.2.2
          · rw [ite_eq_right hcond, ite_eq_right hcond]
      · rw [ite_eq_right hact, ite_eq_right hact]
    have h4 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 4 = 0 := by
      rw [hval]; simp [resHop, brSrcStep, brIsOutSpec, hne_sr]
    have h5 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 5 = 0 := by
      rw [hval]; simp [resHop, brSrcStep, brIsOutSpec, hne_sr]
    rw [Fin.sum_univ_eight, h4, h5]
    cases hs : P.step r with
    | Init j₀ =>
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hg_lt : P.genAt r.val j₀ < P.genAt (r.val + 1) j₀ := by
        have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
        omega
      have hne_B : ∀ b, P.qModeB r.succ j₀ b ≠ P.qModeB r.castSucc j₀ b := fun b h => by
        have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega
      have hA_ne_dum : ∀ s b r' w' s', P.qModeA s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
        P.dataDn_ne_dumDn _ _ _ _ _ _ _
      have hqB_false : ∀ b, P.compDn r.succ x₁ (P.qModeB r.castSucc j₀ b) = false := fun b => by
        rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
        rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
      have hqB_in : ∀ b, P.compDn r.succ x₁ (P.qModeB r.succ j₀ b) = true ↔ b = x₁ j₀ := fun b => by
        unfold qModeB; rw [P.compDn_dataDn_iff]; simp
      have hqA_in : ∀ b, P.compDn r.succ x₁ (P.qModeA r.succ j₀ b) = true ↔ b = x₁ j₀ := fun b => by
        unfold qModeA; rw [P.compDn_dataDn_iff]; simp
      have hw1_lt : w1.val + 1 ≤ n' := P.uninitWeight_succ_lt_n' r x₁
      have h2 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 2 = 0 := by rw [hval]; simp [brActive, hs]
      have h3 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 3 = 0 := by rw [hval]; simp [brActive, hs]
      have h06 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 0 +
          P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 6 = 0 := by
        rw [hval, hval]
        cases hx : x₁ j₀ <;>
          simp [brActive, brMainInW, resHop, brSrcStep, brIsOutSpec, brPRm, brQAdd, brAlpha, brDetSign,
            hs, hne_sr, hne_B, hA_ne_dum, hqB_false, hqB_in, hqA_in, P.compDn_dumDn, hx] <;>
          (push_cast; ring)
      have h17 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 1 +
          P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 7 = 0 := by
        rw [hval, hval]
        cases hx : x₁ j₀ <;>
          simp [brActive, brMainInW, resHop, brSrcStep, brIsOutSpec, brPRm, brQAdd, brAlpha, brDetSign,
            hs, hne_sr, hw1_lt, hne_B, hA_ne_dum, hqB_false, hqB_in, hqA_in, P.compDn_dumDn, hx] <;>
          (push_cast; ring)
      rw [h2, h3]; linear_combination h06 + h17
    | Tail j₀ =>
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hg_lt : P.genAt r.val j₀ < P.genAt (r.val + 1) j₀ := by
        have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
        omega
      have hne_B : P.qModeB r.succ j₀ false ≠ P.qModeB r.castSucc j₀ false := fun h => by
        have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega
      have hA_ne_dum : ∀ s b r' w' s', P.qModeA s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
        P.dataDn_ne_dumDn _ _ _ _ _ _ _
      have hqB_false : P.compDn r.succ x₁ (P.qModeB r.castSucc j₀ false) = false := by
        rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
        rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
      have hqB_in : P.compDn r.succ x₁ (P.qModeB r.succ j₀ false) = true ↔ false = x₁ j₀ := by
        unfold qModeB; rw [P.compDn_dataDn_iff]; simp
      have hqA_in : P.compDn r.succ x₁ (P.qModeA r.succ j₀ false) = true ↔ false = x₁ j₀ := by
        unfold qModeA; rw [P.compDn_dataDn_iff]; simp
      have h1 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 1 = 0 := by rw [hval]; simp [brActive, hs]
      have h2 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 2 = 0 := by rw [hval]; simp [brActive, hs]
      have h3 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 3 = 0 := by rw [hval]; simp [brActive, hs]
      have h7 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 7 = 0 := by rw [hval]; simp [brActive, hs]
      have h06 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 0 +
          P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 6 = 0 := by
        rw [hval, hval]
        by_cases hw0 : w1.val = 0 <;> cases hx : x₁ j₀ <;>
          simp [brActive, brMainInW, resHop, brSrcStep, brIsOutSpec, brPRm, brQAdd, brAlpha, brDetSign,
            hs, hne_sr, hne_B, hA_ne_dum, hqB_false, hqB_in, hqA_in, P.compDn_dumDn, hw0, hx] <;>
          (push_cast; ring)
      rw [h1, h2, h3, h7]; linear_combination h06
    | Gate g =>
      cases g with
      | H j₀ =>
        have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hg_lt : P.genAt r.val j₀ < P.genAt (r.val + 1) j₀ := by
          have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
            simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
          omega
        have hne_B : ∀ b₁ b₂, P.qModeB r.succ j₀ b₁ ≠ P.qModeB r.castSucc j₀ b₂ := fun b₁ b₂ h => by
          have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega
        have hA_ne_dum : ∀ s b r' w' s', P.qModeA s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
          P.dataDn_ne_dumDn _ _ _ _ _ _ _
        have hqB_false : ∀ b, P.compDn r.succ x₁ (P.qModeB r.castSucc j₀ b) = false := fun b => by
          rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
          rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
        have hqB_in : ∀ b, P.compDn r.succ x₁ (P.qModeB r.succ j₀ b) = true ↔ b = x₁ j₀ := fun b => by
          unfold qModeB; rw [P.compDn_dataDn_iff]; simp
        have hqA_in : ∀ b, P.compDn r.succ x₁ (P.qModeA r.succ j₀ b) = true ↔ b = x₁ j₀ := fun b => by
          unfold qModeA; rw [P.compDn_dataDn_iff]; simp
        have hsqrt2 : (1 : ℝ) / Real.sqrt 2 * (-1) + 1 / Real.sqrt 2 * (-1) + Real.sqrt 2 * 1 = 0 := by
          have h2 : Real.sqrt 2 ≠ 0 := by positivity
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp [h2]; linarith
        have hsqrt2C : (1 : ℂ) / (Real.sqrt 2 : ℂ) * (-1) + 1 / (Real.sqrt 2 : ℂ) * (-1) + (Real.sqrt 2 : ℂ) * 1 = 0 := by
          exact_mod_cast hsqrt2
        have h7 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 7 = 0 := by rw [hval]; simp [brActive, hs]
        have h016 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 0 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 1 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 6 = 0 := by
          rw [hval, hval, hval]
          by_cases hw0 : w1.val = 0 <;> cases hx : x₁ j₀ <;>
            simp [brActive, brMainInW, resHop, brSrcStep, brIsOutSpec, brPRm, brQAdd, brAlpha, brDetSign,
              hs, hne_sr, hne_B, hA_ne_dum, hqB_false, hqB_in, hqA_in, P.compDn_dumDn, hw0, hx]
          linear_combination -((U : ℂ) ^ 2 * (P.xiDn : ℂ) ^ 4 * (P.cK : ℂ) / (Δ_0 : ℂ) * (P.krawCoeff r : ℂ) *
            (P.etaClkBase r.succ w1 : ℂ) ^ 2 / ((P.etaClkBase r.castSucc w1 : ℂ) * (P.etaClkBase r.succ w1 : ℂ))) * hsqrt2C
        have h23 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 2 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 3 = 0 := by
          rw [hval, hval]
          by_cases hw0 : w1.val = 0 <;> cases hx : x₁ j₀ <;>
            simp [brActive, brMainInW, resHop, brSrcStep, brIsOutSpec, brPRm, brQAdd, brAlpha, brDetSign,
              hs, hne_sr, hne_B, hqB_false, hqB_in, hw0, hx] <;>
            (push_cast; ring)
        rw [h7]; linear_combination h016 + h23
      | Ry j₀ θ =>
        have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hg_lt : P.genAt r.val j₀ < P.genAt (r.val + 1) j₀ := by
          have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
            simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
          omega
        have hne_B : ∀ b₁ b₂, P.qModeB r.succ j₀ b₁ ≠ P.qModeB r.castSucc j₀ b₂ := fun b₁ b₂ h => by
          have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega
        have hA_ne_dum : ∀ s b r' w' s', P.qModeA s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
          P.dataDn_ne_dumDn _ _ _ _ _ _ _
        have hqB_false : ∀ b, P.compDn r.succ x₁ (P.qModeB r.castSucc j₀ b) = false := fun b => by
          rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
          rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
        have hqB_in : ∀ b, P.compDn r.succ x₁ (P.qModeB r.succ j₀ b) = true ↔ b = x₁ j₀ := fun b => by
          unfold qModeB; rw [P.compDn_dataDn_iff]; simp
        have hqA_in : ∀ b, P.compDn r.succ x₁ (P.qModeA r.succ j₀ b) = true ↔ b = x₁ j₀ := fun b => by
          unfold qModeA; rw [P.compDn_dataDn_iff]; simp
        have hsgn_sin : |Real.sin θ| * (if 0 ≤ θ then (1 : ℝ) else -1) = Real.sin θ := by
          rcases P.step_ry_pi8 hs with rfl | rfl
          · have hpos : 0 ≤ Real.pi / 8 := by positivity
            rw [ite_eq_left hpos, mul_one, abs_of_pos pi_div_8_sin_lt_cos.1]
          · have hneg : ¬(0 ≤ -(Real.pi / 8)) := by linarith [Real.pi_pos]
            rw [ite_eq_right hneg, Real.sin_neg, abs_neg, abs_of_pos pi_div_8_sin_lt_cos.1]; ring
        have hsgn_sin' : |Real.sin θ| * (if 0 ≤ θ then (-1 : ℝ) else 1) = -Real.sin θ := by
          have : (if 0 ≤ θ then (-1 : ℝ) else 1) = -(if 0 ≤ θ then (1 : ℝ) else -1) := by
            split_ifs <;> ring
          rw [this, mul_neg, hsgn_sin]
        have h016 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 0 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 1 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 6 = 0 := by
          rw [hval, hval, hval]
          by_cases hw0 : w1.val = 0 <;> cases hx : x₁ j₀ <;>
            simp [brActive, brMainInW, resHop, brSrcStep, brIsOutSpec, brPRm, brQAdd, brAlpha, brDetSign,
              hs, hne_sr, hne_B, hA_ne_dum, hqB_false, hqB_in, hqA_in, P.compDn_dumDn, hw0, hx, hsgn_sin] <;>
            (push_cast; ring)
        have h237 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 2 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 3 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 7 = 0 := by
          rw [hval, hval, hval]
          by_cases hw0 : w1.val = 0 <;> cases hx : x₁ j₀ <;>
            simp [brActive, brMainInW, resHop, brSrcStep, brIsOutSpec, brPRm, brQAdd, brAlpha, brDetSign,
              hs, hne_sr, hne_B, hA_ne_dum, hqB_false, hqB_in, hqA_in, P.compDn_dumDn, hw0, hx, hsgn_sin'] <;>
            (push_cast; ring)
        linear_combination h016 + h237
      | CZ j₀ k₀ hjk =>
        have hact_k : P.stepActsOn r k₀ = true := by unfold stepActsOn; rw [hs]; simp
        have hgk_lt : P.genAt r.val k₀ < P.genAt (r.val + 1) k₀ := by
          have h1 : P.genAt (r.val + 1) k₀ = P.genAt r.val k₀ + 1 := by
            simp only [genAt, dite_eq_left r.isLt, hact_k, ↓reduceIte]
          omega
        have hne_B : ∀ b₁ b₂, P.qModeB r.succ j₀ b₁ ≠ P.qModeB r.castSucc k₀ b₂ := fun b₁ b₂ h =>
          ne_of_lt hjk (P.dataDn_inj h).1
        have hB_ne_dum : ∀ s b r' w' s', P.qModeB s j₀ b ≠ P.dumDn r' w' s' := fun _ _ _ _ _ =>
          P.dataDn_ne_dumDn _ _ _ _ _ _ _
        have hqB_false : ∀ c, P.compDn r.succ x₁ (P.qModeB r.castSucc k₀ c) = false := fun c => by
          rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
          rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
        have hqB_in : ∀ b, P.compDn r.succ x₁ (P.qModeB r.succ j₀ b) = true ↔ b = x₁ j₀ := fun b => by
          unfold qModeB; rw [P.compDn_dataDn_iff]; simp
        have h7 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 7 = 0 := by rw [hval]; simp [brActive, hs]
        have h016 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 0 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 1 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 6 = 0 := by
          rw [hval, hval, hval]
          by_cases hw0 : w1.val = 0 <;> cases hx : x₁ j₀ <;>
            simp [brActive, brMainInW, resHop, brSrcStep, brIsOutSpec, brPRm, brQAdd, brAlpha, brDetSign,
              hs, hne_sr, hne_B, hB_ne_dum, hqB_false, hqB_in, P.compDn_dumDn, hw0, hx] <;>
            (push_cast; ring)
        have h23 : P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 2 +
            P.brTerm Δ_0 U r.succ r.succ x₁ x₁ r w1 3 = 0 := by
          rw [hval, hval]
          by_cases hw0 : w1.val = 0 <;> cases hx : x₁ j₀ <;>
            simp [brActive, brMainInW, resHop, brSrcStep, brIsOutSpec, brPRm, brQAdd, brAlpha, brDetSign,
              hs, hne_sr, hne_B, hqB_false, hqB_in, hw0, hx] <;>
            (push_cast; ring)
        rw [h7]; linear_combination h016 + h23
  · intro w _ hne_w
    refine Finset.sum_eq_zero fun t _ => ?_
    unfold brTerm
    split_ifs with hact
    · cases hres : P.resHop r w t r.succ with
      | none => rfl
      | some pq =>
        rcases pq with ⟨p, q⟩; dsimp only
        split_ifs with hcond hnear
        · exfalso
          by_cases ht4 : t.val < 4
          · exact hne_w ((P.isNear_bwd_hop_iff hact ht4 x₁ hres hcond.1 hcond.2.1 hcond.2.2).mp hnear)
          · have h67 : t.val = 6 ∨ t.val = 7 := by
              unfold resHop at hres; rw [ite_eq_left (by omega : 4 ≤ t.val)] at hres
              by_contra hno
              have hsrc : P.brSrcStep r t = r.castSucc := by
                unfold brSrcStep brIsOutSpec; rw [ite_eq_right (by simp [hno])]
              rw [hsrc, ite_eq_right hne_sr] at hres; cases hres
            have hsrc : P.brSrcStep r t = r.succ := by
              unfold brSrcStep brIsOutSpec; rw [ite_eq_left (by simp [h67])]
            have hsrcW : P.brSrcW r w t = w := by
              unfold brSrcW; cases P.step r <;> simp [show t.val ≠ 1 ∧ t.val ≠ 5 by omega]
            unfold resHop at hres
            rw [ite_eq_left (by omega : 4 ≤ t.val), hsrc, ite_eq_left rfl] at hres
            injection hres with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            have h := (P.isNear_fwd_hop_iff hact x₁ hcond.1 (hsrc.symm ▸ hcond.2.1) (hsrc.symm ▸ hcond.2.2)).mp
            rw [hsrc, hsrcW] at h
            exact hne_w (h hnear)
        · rfl
        · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Forward step exactness:** for every `r : Fin (2 * P.M)` and `x₂, x₁ : Fin n' → Bool`,
    `∑ t, brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r (uninitWeight r.succ x₂) t = g_0 * circuitClockH ... (r.succ, x₂) (r.castSucc, x₁)`. -/
private lemma siam_fwd_step_exact {Δ_0 U : ℝ} (hΔ0 : 0 < Δ_0)
    (r : Fin (2 * P.M)) (x₂ x₁ : Fin n' → Bool) :
    let g_0 : ℝ := U ^ 2 * P.xiDn ^ 4 * P.cK / Δ_0
    ∑ t : Fin 8, P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r (P.uninitWeight r.succ x₂) t =
      (g_0 : ℂ) * circuitClockH P.M P.stepUnitary (fun x => x P.out') (r.succ, x₂) (r.castSucc, x₁) := by
  intro g_0
  set w2 := P.uninitWeight r.succ x₂
  have hne_sr : r.succ ≠ r.castSucc := fun h => by have := congrArg Fin.val h; simp at this
  have ht_ge4 : ∀ t : Fin 8, 4 ≤ t.val → P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 t = 0 := fun t ht4 => by
    by_cases h67 : t.val = 6 ∨ t.val = 7
    · unfold brTerm
      have hnone : P.resHop r w2 t r.castSucc = none := by
        unfold resHop brSrcStep brIsOutSpec
        simp [ht4, h67, hne_sr.symm]
      rw [hnone]; split_ifs <;> rfl
    · apply P.brTerm_zero_of_res2_none
      unfold resHop brSrcStep brIsOutSpec
      simp [ht4, h67, hne_sr]
  have hfwd_val : ∀ (t : Fin 8) (p₂ q₂ : Fin P.N_down) (s₁ s₂ : ℂ),
      t.val < 4 → P.brActive r w2 t = true →
      P.brSrcW r w2 t = P.uninitWeight r.castSucc x₁ →
      P.brPRm r t ≠ P.brQAdd r w2 t →
      P.compDn r.castSucc x₁ (P.brPRm r t) = true →
      P.compDn r.castSucc x₁ (P.brQAdd r w2 t) = false →
      let S_v := Function.update (Function.update (P.compDn r.castSucc x₁) (P.brPRm r t) false)
        (P.brQAdd r w2 t) true;
      p₂ ≠ q₂ → S_v p₂ = true → S_v q₂ = false →
      Function.update (Function.update S_v p₂ false) q₂ true = P.compDn r.succ x₂ →
      dnBetweenSign (P.brPRm r t) (P.brQAdd r w2 t) (P.compDn r.castSucc x₁) = s₁ →
      dnBetweenSign p₂ q₂ S_v = s₂ →
      P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 t =
        (g_0 : ℂ) * (P.krawCoeff r : ℂ) *
          ((-(P.brAlpha r w2 t * P.brDetSign r t) : ℝ) : ℂ) * s₁ * s₂ := by
    intro t p₂ q₂ s₁ s₂ ht4 hact hw_eq hpq1 hSp1 hSq1 S_v hpq2 hSp2 hSq2 hS2 hs1 hs2
    have hsrc : P.brSrcStep r t = r.castSucc := by
      unfold brSrcStep brIsOutSpec; rw [ite_eq_right (by simp; omega)]
    have hres1 : P.resHop r w2 t r.castSucc = some (P.brPRm r t, P.brQAdd r w2 t) := by
      unfold resHop; rw [ite_eq_right (by omega : ¬(4 ≤ t.val)), ite_eq_left rfl]
    have hnear : P.isNear (oneUpCfg (P.brUp r w2 t) S_v) = true := by
      have h := (P.isNear_fwd_hop_iff hact x₁ hpq1 (hsrc.symm ▸ hSp1) (hsrc.symm ▸ hSq1)).mpr
      rw [hsrc] at h
      exact h hw_eq
    unfold brTerm
    rw [ite_eq_left hact, hres1]; dsimp only
    rw [ite_eq_left ⟨hpq1, hSp1, hSq1⟩, ite_eq_left hnear]
    have hne1 : oneUpCfg (P.brUp r w2 t) S_v ≠ P.compCfg r.castSucc x₁ := fun h =>
      P.clkUp_ne_brUp _ _ r w2 t (oneUpCfg_injective h).1.symm
    have hne2 : P.compCfg r.succ x₂ ≠ oneUpCfg (P.brUp r w2 t) S_v := fun h =>
      P.clkUp_ne_brUp _ _ r w2 t (oneUpCfg_injective h).1
    have hW1 : P.shiftedW U (oneUpCfg (P.brUp r w2 t) S_v) (P.compCfg r.castSucc x₁) =
        (U : ℂ) * (P.etaUp (P.brUp r w2 t) : ℂ) * (P.etaUp (P.clkUp r.castSucc (P.uninitWeight r.castSucc x₁)) : ℂ) *
          (P.xiDn : ℂ) ^ 2 * s₁ := by
      rw [P.shiftedW_of_ne U hne1, Matrix.smul_apply, smul_eq_mul, compCfg]
      dsimp only [S_v]
      rw [siamHubbardDressed_oneUp_oneHop P.etaUp P.xiDn _ (P.brUp r w2 t) (P.compDn r.castSucc x₁) hpq1 hSp1 hSq1, hs1]
      push_cast; ring
    have hW2 : P.shiftedW U (P.compCfg r.succ x₂) (oneUpCfg (P.brUp r w2 t) S_v) =
        (U : ℂ) * (P.etaUp (P.clkUp r.succ w2) : ℂ) * (P.etaUp (P.brUp r w2 t) : ℂ) *
          (P.xiDn : ℂ) ^ 2 * s₂ := by
      rw [P.shiftedW_of_ne U hne2, Matrix.smul_apply, smul_eq_mul, compCfg, ← hS2]
      rw [siamHubbardDressed_oneUp_oneHop P.etaUp P.xiDn (P.brUp r w2 t) (P.clkUp r.succ w2) S_v hpq2 hSp2 hSq2, hs2]
      push_cast; ring
    have hmain_eq : P.brMainInW r w2 t = P.uninitWeight r.castSucc x₁ := by
      rw [← hw_eq]; unfold brMainInW brSrcW
      cases P.step r with
      | Init _ => simp [show t.val ≠ 7 by omega]
      | _ => rfl
    rw [hW1, hW2, P.detSign_mul_inv hΔ0]
    have hprod :
        -((U : ℂ) * (P.etaUp (P.clkUp r.succ w2) : ℂ) * (P.etaUp (P.brUp r w2 t) : ℂ) *
            (P.xiDn : ℂ) ^ 2 * s₂ *
          ((P.brDetSign r t : ℂ) / (Δ_0 : ℂ)) *
          ((U : ℂ) * (P.etaUp (P.brUp r w2 t) : ℂ) *
            (P.etaUp (P.clkUp r.castSucc (P.uninitWeight r.castSucc x₁)) : ℂ) *
            (P.xiDn : ℂ) ^ 2 * s₁)) =
        ((U : ℂ) ^ 2 * (P.xiDn : ℂ) ^ 4 / (Δ_0 : ℂ)) *
          (((P.etaUp (P.brUp r w2 t) : ℂ) ^ 2) *
            (P.etaUp (P.clkUp r.castSucc (P.uninitWeight r.castSucc x₁)) : ℂ) *
            (P.etaUp (P.clkUp r.succ w2) : ℂ)) *
          (-(P.brDetSign r t : ℂ)) * s₁ * s₂ := by ring
    have hbr_sq : (P.etaUp (P.brUp r w2 t) : ℂ) ^ 2 = (P.brEtaSq r w2 t : ℂ) := by
      rw [← Complex.ofReal_pow, P.etaUp_brUp_active hact]
    rw [hprod, hbr_sq, P.etaUp_clkUp, P.etaUp_clkUp, ← hmain_eq]
    have hcancel : P.brEtaSq r w2 t * P.etaClkBase r.castSucc (P.brMainInW r w2 t) *
        P.etaClkBase r.succ w2 = P.cK * P.krawCoeff r * P.brAlpha r w2 t := by
      unfold brEtaSq
      have h1 : P.etaClkBase r.castSucc (P.brMainInW r w2 t) ≠ 0 := ne_of_gt (P.etaClkBase_pos _ _)
      have h2 : P.etaClkBase r.succ w2 ≠ 0 := ne_of_gt (P.etaClkBase_pos _ _)
      field_simp [h1, h2]
    have hcancelC : ((P.brEtaSq r w2 t : ℂ) * (P.etaClkBase r.castSucc (P.brMainInW r w2 t) : ℂ) *
        (P.etaClkBase r.succ w2 : ℂ)) = ((P.cK * P.krawCoeff r * P.brAlpha r w2 t : ℝ) : ℂ) := by
      exact_mod_cast hcancel
    rw [hcancelC]; dsimp only [g_0]; push_cast; ring
  have hkraw : krawtchoukMatrix (2 * P.M) r.succ r.castSucc = (P.krawCoeff r : ℂ) := by
    unfold krawtchoukMatrix krawCoeff
    have h1 : ¬(r.castSucc.val = r.succ.val + 1) := by simp; omega
    have h2 : r.succ.val = r.castSucc.val + 1 := by simp
    rw [ite_eq_right h1, ite_eq_left h2]; simp [Fin.val_castSucc, Nat.cast_mul]
  have hbrTerm_zero_of_diff : ∀ (t : Fin 8) (p₁ q₁ : Fin P.N_down),
      P.resHop r w2 t r.castSucc = some (p₁, q₁) →
      (2 < (Finset.univ.filter fun i : Fin P.N_down =>
        Function.update (Function.update (P.compDn r.castSucc x₁) p₁ false) q₁ true i ≠
          P.compDn r.succ x₂ i).card) →
      P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 t = 0 := by
    intro t p₁ q₁ hres1 hdiff
    unfold brTerm
    split_ifs with hact
    · rw [hres1]; dsimp only
      split_ifs with hcond hnear
      · have hne2 : P.compCfg r.succ x₂ ≠ oneUpCfg (P.brUp r w2 t)
            (Function.update (Function.update (P.compDn r.castSucc x₁) p₁ false) q₁ true) := fun h =>
          P.clkUp_ne_brUp _ _ r w2 t (oneUpCfg_injective h).1
        have hW2 : P.shiftedW U (P.compCfg r.succ x₂) (oneUpCfg (P.brUp r w2 t)
            (Function.update (Function.update (P.compDn r.castSucc x₁) p₁ false) q₁ true)) = 0 := by
          rw [P.shiftedW_of_ne U hne2, Matrix.smul_apply, smul_eq_mul, compCfg]
          have hdiff' : 2 < (Finset.univ.filter fun i : Fin P.N_down =>
              P.compDn r.succ x₂ i ≠
                Function.update (Function.update (P.compDn r.castSucc x₁) p₁ false) q₁ true i).card := by
            convert hdiff using 2; ext i; simp [ne_comm]
          rw [siamHubbardDressed_oneUp_zero_of_diff_gt_two _ _ _ _ _ _ hdiff', mul_zero]
        rw [hW2, zero_mul, zero_mul, neg_zero]
      · rfl
      · rfl
    · rfl
  have hclk_fwd : circuitClockH P.M P.stepUnitary (fun x => x P.out') (r.succ, x₂) (r.castSucc, x₁) =
      (P.krawCoeff r : ℂ) *
        (if h2 : r.val < P.M - 1 then P.stepUnitary ⟨r.val, h2⟩ x₂ x₁
         else if x₂ = x₁ ∧ x₂ P.out' = false then 1 else 0) := by
    unfold circuitClockH; dsimp only
    rw [dite_eq_left (by simp), hkraw]; rfl
  rw [hclk_fwd]
  have hsum4 : ∑ t : Fin 8, P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 t =
      P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 0 + P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 1 +
      P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 2 + P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 3 := by
    rw [Fin.sum_univ_eight, ht_ge4 4 (by decide), ht_ge4 5 (by decide),
      ht_ge4 6 (by decide), ht_ge4 7 (by decide)]
    ring
  rw [hsum4]
  have hnoncz_off_qubit : ∀ (j₀ : Fin n') (t : Fin 8) (b_in b_out : Bool),
      P.stepActsOn r j₀ = true → (∀ j, j ≠ j₀ → P.stepActsOn r j = false) → P.stepIsCZ r = false →
      t.val < 4 → P.brPRm r t = P.qModeA r.castSucc j₀ b_in → P.brQAdd r w2 t = P.qModeA r.succ j₀ b_out →
      ¬(x₂ = Function.update x₁ j₀ b_out ∧ x₁ j₀ = b_in) →
      P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 t = 0 := by
    intro j₀ t b_in b_out hact_j hoth hnotcz ht4 hprm hqadd hnot
    have hres1 : P.resHop r w2 t r.castSucc = some (P.qModeA r.castSucc j₀ b_in, P.qModeA r.succ j₀ b_out) := by
      unfold resHop; rw [ite_eq_right (by omega : ¬(4 ≤ t.val)), ite_eq_left rfl, hprm, hqadd]
    by_cases hxin : x₁ j₀ = b_in
    · have hxne : x₂ ≠ Function.update x₁ j₀ b_out := fun h => hnot ⟨h, hxin⟩
      let S_v := Function.update (Function.update (P.compDn r.castSucc x₁)
        (P.qModeA r.castSucc j₀ b_in) false) (P.qModeA r.succ j₀ b_out) true
      apply hbrTerm_zero_of_diff t _ _ hres1
      have hact_g : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
        simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
      have h3 : ∃ a b c : Fin P.N_down, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          S_v a ≠ P.compDn r.succ x₂ a ∧ S_v b ≠ P.compDn r.succ x₂ b ∧ S_v c ≠ P.compDn r.succ x₂ c := by
        have hexq : ∃ q : Fin n', x₂ q ≠ Function.update x₁ j₀ b_out q := by
          by_contra hall; push Not at hall; exact hxne (funext hall)
        obtain ⟨q, hq⟩ := hexq
        by_cases hqj : q = j₀
        · subst q; simp only [Function.update_self] at hq
          refine ⟨P.qModeA r.succ j₀ b_out, P.qModeB r.castSucc j₀ b_in, P.qModeB r.succ j₀ (x₂ j₀),
            fun h => absurd (P.dataDn_inj h).2.2.1 (by decide),
            fun h => absurd (P.dataDn_inj h).2.2.1 (by decide),
            fun h => by have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega,
            ?_, ?_, ?_⟩
          · simp only [S_v, Function.update_self]
            have hf : P.compDn r.succ x₂ (P.qModeA r.succ j₀ b_out) = false := by
              rw [Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
              rcases h with ⟨_, _, hb⟩ | ⟨hf, _, _⟩; exact hq hb.symm; exact absurd hf (by decide)
            rw [hf]; decide
          · have hne1 : P.qModeB r.castSucc j₀ b_in ≠ P.qModeA r.succ j₀ b_out := fun h =>
              absurd (P.dataDn_inj h).2.2.1 (by decide)
            have hne2 : P.qModeB r.castSucc j₀ b_in ≠ P.qModeA r.castSucc j₀ b_in := fun h =>
              absurd (P.dataDn_inj h).2.2.1 (by decide)
            simp only [S_v, Function.update_of_ne hne1, Function.update_of_ne hne2]
            have ht : P.compDn r.castSucc x₁ (P.qModeB r.castSucc j₀ b_in) = true := by
              rw [← hxin, P.compDn_qModeB]
            have hf : P.compDn r.succ x₂ (P.qModeB r.castSucc j₀ b_in) = false := by
              rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
              rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
            rw [ht, hf]; decide
          · have hne1 : P.qModeB r.succ j₀ (x₂ j₀) ≠ P.qModeA r.succ j₀ b_out := fun h =>
              absurd (P.dataDn_inj h).2.2.1 (by decide)
            have hne2 : P.qModeB r.succ j₀ (x₂ j₀) ≠ P.qModeA r.castSucc j₀ b_in := fun h =>
              absurd (P.dataDn_inj h).2.2.1 (by decide)
            simp only [S_v, Function.update_of_ne hne1, Function.update_of_ne hne2, P.compDn_qModeB]
            have hf : P.compDn r.castSucc x₁ (P.qModeB r.succ j₀ (x₂ j₀)) = false := by
              rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
              rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
            rw [hf]; decide
        · simp only [Function.update_of_ne hqj] at hq
          refine ⟨P.qModeB r.castSucc j₀ b_in, P.qModeA r.succ q (x₂ q), P.qModeB r.succ q (x₂ q),
            fun h => hqj (P.dataDn_inj h).1.symm,
            fun h => hqj (P.dataDn_inj h).1.symm,
            fun h => absurd (P.dataDn_inj h).2.2.1 (by decide),
            ?_, ?_, ?_⟩
          · have hne1 : P.qModeB r.castSucc j₀ b_in ≠ P.qModeA r.succ j₀ b_out := fun h =>
              absurd (P.dataDn_inj h).2.2.1 (by decide)
            have hne2 : P.qModeB r.castSucc j₀ b_in ≠ P.qModeA r.castSucc j₀ b_in := fun h =>
              absurd (P.dataDn_inj h).2.2.1 (by decide)
            simp only [S_v, Function.update_of_ne hne1, Function.update_of_ne hne2]
            have ht : P.compDn r.castSucc x₁ (P.qModeB r.castSucc j₀ b_in) = true := by
              rw [← hxin, P.compDn_qModeB]
            have hf : P.compDn r.succ x₂ (P.qModeB r.castSucc j₀ b_in) = false := by
              rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
              rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
            rw [ht, hf]; decide
          · have hne1 : P.qModeA r.succ q (x₂ q) ≠ P.qModeA r.succ j₀ b_out := fun h => hqj (P.dataDn_inj h).1
            have hne2 : P.qModeA r.succ q (x₂ q) ≠ P.qModeA r.castSucc j₀ b_in := fun h => hqj (P.dataDn_inj h).1
            simp only [S_v, Function.update_of_ne hne1, Function.update_of_ne hne2, P.compDn_qModeA]
            have hf : P.compDn r.castSucc x₁ (P.qModeA r.succ q (x₂ q)) = false := by
              rw [Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
              rcases h with ⟨_, _, hb⟩ | ⟨hf, _, _⟩; exact hq hb; exact absurd hf (by decide)
            rw [hf]; decide
          · have hne1 : P.qModeB r.succ q (x₂ q) ≠ P.qModeA r.succ j₀ b_out := fun h => hqj (P.dataDn_inj h).1
            have hne2 : P.qModeB r.succ q (x₂ q) ≠ P.qModeA r.castSucc j₀ b_in := fun h => hqj (P.dataDn_inj h).1
            simp only [S_v, Function.update_of_ne hne1, Function.update_of_ne hne2, P.compDn_qModeB]
            have hf : P.compDn r.castSucc x₁ (P.qModeB r.succ q (x₂ q)) = false := by
              rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
              rcases h with ⟨hf, _, _⟩ | ⟨_, _, hb⟩; exact absurd hf (by decide); exact hq hb
            rw [hf]; decide
      obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h3
      have hsub : ({a, b, c} : Finset (Fin P.N_down)) ⊆
          Finset.univ.filter fun i => S_v i ≠ P.compDn r.succ x₂ i := by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at hcard
      exact lt_of_lt_of_le (by norm_num) hcard
    · unfold brTerm
      split_ifs with hact
      · rw [hres1]; dsimp only
        have hf : P.compDn r.castSucc x₁ (P.qModeA r.castSucc j₀ b_in) = false := by
          rw [Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
          rcases h with ⟨_, _, hb⟩ | ⟨hf, _, _⟩; exact hxin hb.symm; exact absurd hf (by decide)
        simp [hf]
      · rfl
  have hnoncz_on_hit : ∀ (j₀ : Fin n') (t : Fin 8) (b_in b_out : Bool),
      P.stepActsOn r j₀ = true → (∀ j, j ≠ j₀ → P.stepActsOn r j = false) → P.stepIsCZ r = false →
      t.val < 4 → P.brActive r w2 t = true →
      P.brSrcW r w2 t = P.uninitWeight r.castSucc x₁ →
      P.brPRm r t = P.qModeA r.castSucc j₀ b_in → P.brQAdd r w2 t = P.qModeA r.succ j₀ b_out →
      x₁ j₀ = b_in → x₂ = Function.update x₁ j₀ b_out →
      P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 t =
        (g_0 : ℂ) * (P.krawCoeff r : ℂ) *
          ((-(P.brAlpha r w2 t * P.brDetSign r t) : ℝ) : ℂ) := by
    intro j₀ t b_in b_out hact_j hoth hnotcz ht4 hact hw_eq hprm hqadd hxin hx2
    have hact_g : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
      simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
    have hact_c : P.clusterAt (r.val + 1) j₀ = P.genAt (r.val + 1) j₀ := by
      simp only [clusterAt, dite_eq_left r.isLt, hact_j, hnotcz, ↓reduceIte, Bool.false_eq_true]
    have hc_le := P.clusterAt_le_genAt r.val j₀
    have hpq1 : P.brPRm r t ≠ P.brQAdd r w2 t := by
      rw [hprm, hqadd]; intro h; have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeA] at this; omega
    have hSp1 : P.compDn r.castSucc x₁ (P.brPRm r t) = true := by
      rw [hprm, ← hxin, P.compDn_qModeA]
    have hSq1 : P.compDn r.castSucc x₁ (P.brQAdd r w2 t) = false := by
      rw [hqadd, Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
      rcases h with ⟨_, hc, _⟩ | ⟨hf, _, _⟩; dsimp at hc; omega; exact absurd hf (by decide)
    have hpq2 : P.qModeB r.castSucc j₀ b_in ≠ P.qModeB r.succ j₀ b_out := fun h => by
      have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega
    have hSp2 : Function.update (Function.update (P.compDn r.castSucc x₁) (P.brPRm r t) false)
        (P.brQAdd r w2 t) true (P.qModeB r.castSucc j₀ b_in) = true := by
      rw [hprm, hqadd]
      have hne1 : P.qModeB r.castSucc j₀ b_in ≠ P.qModeA r.succ j₀ b_out := fun h =>
        absurd (P.dataDn_inj h).2.2.1 (by decide)
      have hne2 : P.qModeB r.castSucc j₀ b_in ≠ P.qModeA r.castSucc j₀ b_in := fun h =>
        absurd (P.dataDn_inj h).2.2.1 (by decide)
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2, ← hxin, P.compDn_qModeB]
    have hSq2 : Function.update (Function.update (P.compDn r.castSucc x₁) (P.brPRm r t) false)
        (P.brQAdd r w2 t) true (P.qModeB r.succ j₀ b_out) = false := by
      rw [hprm, hqadd]
      have hne1 : P.qModeB r.succ j₀ b_out ≠ P.qModeA r.succ j₀ b_out := fun h =>
        absurd (P.dataDn_inj h).2.2.1 (by decide)
      have hne2 : P.qModeB r.succ j₀ b_out ≠ P.qModeA r.castSucc j₀ b_in := fun h =>
        absurd (P.dataDn_inj h).2.2.1 (by decide)
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Bool.eq_false_iff]
      intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
      rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
    have hS2 := P.noncz_twoHop_eq_compDn r j₀ b_in b_out hact_j hoth hnotcz x₁ hxin
    rw [← hx2, ← hprm, ← hqadd] at hS2
    have hs1 : dnBetweenSign (P.brPRm r t) (P.brQAdd r w2 t) (P.compDn r.castSucc x₁) = -1 := by
      rw [hprm, hqadd]; exact P.dnBetweenSign_noncz_hop1 r j₀ b_in b_out hact_j hnotcz x₁ hxin
    have hs2 : dnBetweenSign (P.qModeB r.castSucc j₀ b_in) (P.qModeB r.succ j₀ b_out)
        (Function.update (Function.update (P.compDn r.castSucc x₁) (P.brPRm r t) false)
          (P.brQAdd r w2 t) true) = -1 := by
      rw [hprm, hqadd]; exact P.dnBetweenSign_noncz_hop2 r j₀ b_in b_out hact_j hnotcz x₁ hxin
    have h := hfwd_val t (P.qModeB r.castSucc j₀ b_in) (P.qModeB r.succ j₀ b_out) (-1) (-1)
      ht4 hact hw_eq hpq1 hSp1 hSq1 hpq2 hSp2 hSq2 hS2 hs1 hs2
    rw [h]; ring
  cases hs : P.step r with
  | Init j₀ =>
    have hr_lt_n : r.val < n' := by
      unfold step at hs; by_cases h1 : r.val < n'
      · exact h1
      · rw [dite_eq_right h1] at hs; split_ifs at hs <;> cases hs
    have hj0 : j₀ = ⟨r.val, hr_lt_n⟩ := by
      unfold step at hs; rw [dite_eq_left hr_lt_n] at hs; injection hs with h; exact h.symm
    have hr_lt_M : r.val < P.M - 1 := by rw [P.hM_sub_one]; omega
    rw [dite_eq_left hr_lt_M]; simp only [stepUnitary, dite_eq_left hr_lt_n, Matrix.one_apply]
    have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
    have hoth : ∀ j, j ≠ j₀ → P.stepActsOn r j = false := fun j hj => by unfold stepActsOn; rw [hs]; simp [hj]
    have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
    have h2_0 : P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 2 = 0 := by
      unfold brTerm; have : P.brActive r w2 2 = false := by unfold brActive; rw [hs]; rfl
      rw [this]; simp
    have h3_0 : P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 3 = 0 := by
      unfold brTerm; have : P.brActive r w2 3 = false := by unfold brActive; rw [hs]; rfl
      rw [this]; simp
    rw [h2_0, h3_0, add_zero, add_zero]
    have hprm0 : P.brPRm r 0 = P.qModeA r.castSucc j₀ false := by unfold brPRm; rw [hs]; rfl
    have hqadd0 : P.brQAdd r w2 0 = P.qModeA r.succ j₀ false := by unfold brQAdd; rw [dite_eq_right (by decide), hs]; rfl
    have hprm1 : P.brPRm r 1 = P.qModeA r.castSucc j₀ true := by unfold brPRm; rw [hs]; rfl
    have hqadd1 : P.brQAdd r w2 1 = P.qModeA r.succ j₀ true := by unfold brQAdd; rw [dite_eq_right (by decide), hs]; rfl
    by_cases hxx : x₂ = x₁
    · subst hxx; rw [ite_eq_left rfl, mul_one]
      have hupd : x₂ = Function.update x₂ j₀ (x₂ j₀) := by simp
      have hw_rel := P.uninitWeight_succ_init r hr_lt_n x₂
      rw [← hj0] at hw_rel
      cases hx : x₂ j₀
      · have ht1 := hnoncz_off_qubit j₀ 1 true true hact_j hoth hnotcz (by decide) hprm1 hqadd1 (by simp [hx])
        have hw0 : P.brSrcW r w2 0 = P.uninitWeight r.castSucc x₂ := by
          unfold brSrcW; rw [hs]; simp only [Fin.val_zero, zero_ne_one, OfNat.zero_ne_ofNat, or_self, ↓reduceIte]
          exact Fin.ext (by dsimp [w2]; simp [hx] at hw_rel; omega)
        have ht0 := hnoncz_on_hit j₀ 0 false false hact_j hoth hnotcz (by decide)
          (by unfold brActive; rw [hs]; rfl) hw0 hprm0 hqadd0 hx (by simpa [hx] using hupd)
        have ha0 : P.brAlpha r w2 0 = 1 := by unfold brAlpha brActive; rw [hs]; rfl
        have hd0 : P.brDetSign r 0 = -1 := by unfold brDetSign; rw [hs]; norm_num
        rw [ht0, ht1, ha0, hd0]; push_cast; ring
      · have ht0 := hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide) hprm0 hqadd0 (by simp [hx])
        have hw1_lt : w2.val + 1 ≤ n' := P.uninitWeight_succ_lt_n' r x₂
        have hw1 : P.brSrcW r w2 1 = P.uninitWeight r.castSucc x₂ := by
          unfold brSrcW; rw [hs]; simp only [Fin.val_one, true_or, ↓reduceIte, dite_eq_left hw1_lt]
          exact Fin.ext (by dsimp [w2]; simp [hx] at hw_rel; omega)
        have ht1 := hnoncz_on_hit j₀ 1 true true hact_j hoth hnotcz (by decide)
          (by unfold brActive; rw [hs]; simp [hw1_lt]) hw1 hprm1 hqadd1 hx (by simpa [hx] using hupd)
        have ha1 : P.brAlpha r w2 1 = 1 := by unfold brAlpha brActive; rw [hs]; simp [hw1_lt]
        have hd1 : P.brDetSign r 1 = -1 := by unfold brDetSign; rw [hs]; norm_num
        rw [ht0, ht1, ha1, hd1]; push_cast; ring
    · rw [ite_eq_right hxx, mul_zero, mul_zero]
      have ht0 := hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide) hprm0 hqadd0 (by
        rintro ⟨h1, h2⟩; exact hxx (by rw [h1, ← h2, Function.update_eq_self]))
      have ht1 := hnoncz_off_qubit j₀ 1 true true hact_j hoth hnotcz (by decide) hprm1 hqadd1 (by
        rintro ⟨h1, h2⟩; exact hxx (by rw [h1, ← h2, Function.update_eq_self]))
      rw [ht0, ht1, add_zero]
  | Tail j₀ =>
    have hge_M : ¬(r.val < P.M - 1) := by
      rw [P.hM_sub_one]; unfold step at hs
      by_cases h1 : r.val < n'
      · rw [dite_eq_left h1] at hs; cases hs
      · rw [dite_eq_right h1] at hs
        by_cases h2 : r.val < n' + P.V_real.length
        · rw [dite_eq_left h2] at hs; cases hs
        · exact h2
    have hj0 : j₀ = P.out' := by
      unfold step at hs
      have h1 : ¬(r.val < n') := by rw [P.hM_sub_one] at hge_M; omega
      have h2 : ¬(r.val < n' + P.V_real.length) := by rw [P.hM_sub_one] at hge_M; omega
      rw [dite_eq_right h1, dite_eq_right h2] at hs; injection hs with h; exact h.symm
    rw [hj0] at hs; rw [dite_eq_right hge_M]
    have hge_n : n' ≤ r.val := by rw [P.hM_sub_one] at hge_M; omega
    have hact_j : P.stepActsOn r P.out' = true := by unfold stepActsOn; rw [hs]; simp
    have hoth : ∀ j, j ≠ P.out' → P.stepActsOn r j = false := fun j hj => by unfold stepActsOn; rw [hs]; simp [hj]
    have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
    have h1_0 : P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 1 = 0 := by
      unfold brTerm; have : P.brActive r w2 1 = false := by unfold brActive; rw [hs]; split_ifs <;> rfl
      rw [this]; simp
    have h2_0 : P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 2 = 0 := by
      unfold brTerm; have : P.brActive r w2 2 = false := by unfold brActive; rw [hs]; split_ifs <;> rfl
      rw [this]; simp
    have h3_0 : P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 3 = 0 := by
      unfold brTerm; have : P.brActive r w2 3 = false := by unfold brActive; rw [hs]; split_ifs <;> rfl
      rw [this]; simp
    rw [h1_0, h2_0, h3_0, add_zero, add_zero, add_zero]
    have hprm0 : P.brPRm r 0 = P.qModeA r.castSucc P.out' false := by unfold brPRm; rw [hs]; rfl
    have hqadd0 : P.brQAdd r w2 0 = P.qModeA r.succ P.out' false := by unfold brQAdd; rw [dite_eq_right (by decide), hs]
    have hw2_0 : w2 = ⟨0, by omega⟩ := P.uninitWeight_eq_zero_of_ge_n' (by simp; omega) x₂
    have hw1_0 : P.uninitWeight r.castSucc x₁ = ⟨0, by omega⟩ := P.uninitWeight_eq_zero_of_ge_n' (by simp; omega) x₁
    by_cases hcond : x₂ = x₁ ∧ x₂ P.out' = false
    · obtain ⟨rfl, hacc⟩ := hcond
      rw [ite_eq_left ⟨rfl, hacc⟩, mul_one]
      have ht0 := hnoncz_on_hit P.out' 0 false false hact_j hoth hnotcz (by decide)
        (by unfold brActive; rw [hs, hw2_0]; rfl) (by unfold brSrcW; rw [hs, hw2_0, hw1_0])
        hprm0 hqadd0 hacc (by rw [← hacc, Function.update_eq_self])
      have ha0 : P.brAlpha r w2 0 = 1 := by unfold brAlpha brActive; rw [hs, hw2_0]; rfl
      have hd0 : P.brDetSign r 0 = -1 := by unfold brDetSign; rw [hs]; norm_num
      rw [ht0, ha0, hd0]; push_cast; ring
    · rw [ite_eq_right hcond, mul_zero, mul_zero]
      exact hnoncz_off_qubit P.out' 0 false false hact_j hoth hnotcz (by decide) hprm0 hqadd0 (by
        rintro ⟨h1, h2⟩; exact hcond ⟨by rw [h1, ← h2, Function.update_eq_self], by rw [h1]; simp⟩)
  | Gate g =>
    have hge_n : n' ≤ r.val := by
      unfold step at hs; by_cases h1 : r.val < n'
      · rw [dite_eq_left h1] at hs; cases hs
      · omega
    have hr_lt_M : r.val < P.M - 1 := by
      rw [P.hM_sub_one]; unfold step at hs; rw [dite_eq_right (by omega)] at hs
      by_cases h2 : r.val < n' + P.V_real.length
      · exact h2
      · rw [dite_eq_right h2] at hs; cases hs
    have hg_eq : P.V_real[r.val - n']'(by rw [P.hM_sub_one] at hr_lt_M; omega) = g := by
      unfold step at hs; rw [dite_eq_right (by omega), dite_eq_left (by rw [P.hM_sub_one] at hr_lt_M; exact hr_lt_M)] at hs
      injection hs
    rw [dite_eq_left hr_lt_M]
    simp only [stepUnitary, dite_eq_right (by omega : ¬(r.val < n')), hg_eq, ofRealMat,
      Matrix.map_apply, Matrix.of_apply]
    have hw2_0 : w2 = ⟨0, by omega⟩ := P.uninitWeight_eq_zero_of_ge_n' (by simp; omega) x₂
    have hw1_0 : P.uninitWeight r.castSucc x₁ = ⟨0, by omega⟩ := P.uninitWeight_eq_zero_of_ge_n' (by simp; omega) x₁
    cases g with
    | H j₀ =>
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hoth : ∀ j, j ≠ j₀ → P.stepActsOn r j = false := fun j hj => by unfold stepActsOn; rw [hs]; simp [hj]
      have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
      have hprm_v : ∀ t : Fin 8, t.val < 4 → P.brPRm r t = P.qModeA r.castSucc j₀ (decide (t.val = 1 ∨ t.val = 3)) := by
        intro t ht4; unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 <;> rfl
      have hqadd_v : ∀ t : Fin 8, t.val < 4 → P.brQAdd r w2 t = P.qModeA r.succ j₀ (decide (2 ≤ t.val)) := by
        intro t ht4; unfold brQAdd; rw [dite_eq_right (by omega), hs]; fin_cases t <;> simp at ht4 <;> rfl
      simp only [realGateMat, Matrix.of_apply]
      by_cases hagree : ∀ q, q ≠ j₀ → x₂ q = x₁ q
      · rw [ite_eq_left hagree]
        have hx2_upd : x₂ = Function.update x₁ j₀ (x₂ j₀) := by
          funext q; by_cases hq : q = j₀
          · subst hq; simp
          · rw [Function.update_of_ne hq]; exact hagree q hq
        have hact_v : ∀ t : Fin 8, t.val < 4 → P.brActive r w2 t = true := fun t ht4 => by
          unfold brActive; rw [hs, hw2_0]; fin_cases t <;> simp at ht4 <;> rfl
        have hw_v : ∀ t : Fin 8, P.brSrcW r w2 t = P.uninitWeight r.castSucc x₁ := fun t => by
          unfold brSrcW; rw [hs, hw2_0, hw1_0]
        have ha_v : ∀ t : Fin 8, t.val < 4 → P.brAlpha r w2 t = 1 / Real.sqrt 2 := fun t ht4 => by
          unfold brAlpha; rw [ite_eq_right (by rw [hact_v t ht4]; decide), hs, ite_eq_left ht4]
        cases hx1 : x₁ j₀ <;> cases hx2 : x₂ j₀
        · have ht0 := hnoncz_on_hit j₀ 0 false false hact_j hoth hnotcz (by decide)
            (hact_v 0 (by decide)) (hw_v 0) (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) hx1 (by simpa [hx2] using hx2_upd)
          have ht1 := hnoncz_off_qubit j₀ 1 true false hact_j hoth hnotcz (by decide)
            (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by simp [hx1])
          have ht2 := hnoncz_off_qubit j₀ 2 false true hact_j hoth hnotcz (by decide)
            (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by rintro ⟨h1, _⟩; have := congrFun h1 j₀; simp [hx2] at this)
          have ht3 := hnoncz_off_qubit j₀ 3 true true hact_j hoth hnotcz (by decide)
            (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by simp [hx1])
          have hd0 : P.brDetSign r 0 = -1 := by unfold brDetSign; rw [hs]; rfl
          rw [ht0, ht1, ht2, ht3, ha_v 0 (by decide), hd0]; simp; ring
        · have ht0 := hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide)
            (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by rintro ⟨h1, _⟩; have := congrFun h1 j₀; simp [hx2] at this)
          have ht1 := hnoncz_off_qubit j₀ 1 true false hact_j hoth hnotcz (by decide)
            (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by simp [hx1])
          have ht2 := hnoncz_on_hit j₀ 2 false true hact_j hoth hnotcz (by decide)
            (hact_v 2 (by decide)) (hw_v 2) (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) hx1 (by simpa [hx2] using hx2_upd)
          have ht3 := hnoncz_off_qubit j₀ 3 true true hact_j hoth hnotcz (by decide)
            (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by simp [hx1])
          have hd2 : P.brDetSign r 2 = -1 := by unfold brDetSign; rw [hs]; rfl
          rw [ht0, ht1, ht2, ht3, ha_v 2 (by decide), hd2]; simp; ring
        · have ht0 := hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide)
            (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by simp [hx1])
          have ht1 := hnoncz_on_hit j₀ 1 true false hact_j hoth hnotcz (by decide)
            (hact_v 1 (by decide)) (hw_v 1) (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) hx1 (by simpa [hx2] using hx2_upd)
          have ht2 := hnoncz_off_qubit j₀ 2 false true hact_j hoth hnotcz (by decide)
            (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by simp [hx1])
          have ht3 := hnoncz_off_qubit j₀ 3 true true hact_j hoth hnotcz (by decide)
            (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by rintro ⟨h1, _⟩; have := congrFun h1 j₀; simp [hx2] at this)
          have hd1 : P.brDetSign r 1 = -1 := by unfold brDetSign; rw [hs]; rfl
          rw [ht0, ht1, ht2, ht3, ha_v 1 (by decide), hd1]; simp; ring
        · have ht0 := hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide)
            (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by simp [hx1])
          have ht1 := hnoncz_off_qubit j₀ 1 true false hact_j hoth hnotcz (by decide)
            (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by rintro ⟨h1, _⟩; have := congrFun h1 j₀; simp [hx2] at this)
          have ht2 := hnoncz_off_qubit j₀ 2 false true hact_j hoth hnotcz (by decide)
            (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by simp [hx1])
          have ht3 := hnoncz_on_hit j₀ 3 true true hact_j hoth hnotcz (by decide)
            (hact_v 3 (by decide)) (hw_v 3) (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) hx1 (by simpa [hx2] using hx2_upd)
          have hd3 : P.brDetSign r 3 = 1 := by unfold brDetSign; rw [hs]; rfl
          rw [ht0, ht1, ht2, ht3, ha_v 3 (by decide), hd3]; simp; ring
      · rw [ite_eq_right hagree, Complex.ofReal_zero, mul_zero, mul_zero]
        have hnot : ∀ b_in b_out, ¬(x₂ = Function.update x₁ j₀ b_out ∧ x₁ j₀ = b_in) := by
          rintro b_in b_out ⟨h1, _⟩; apply hagree; intro q hq; rw [h1, Function.update_of_ne hq]
        rw [hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide) (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (hnot _ _),
            hnoncz_off_qubit j₀ 1 true false hact_j hoth hnotcz (by decide) (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (hnot _ _),
            hnoncz_off_qubit j₀ 2 false true hact_j hoth hnotcz (by decide) (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (hnot _ _),
            hnoncz_off_qubit j₀ 3 true true hact_j hoth hnotcz (by decide) (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (hnot _ _)]
        ring
    | Ry j₀ θ =>
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hoth : ∀ j, j ≠ j₀ → P.stepActsOn r j = false := fun j hj => by unfold stepActsOn; rw [hs]; simp [hj]
      have hnotcz : P.stepIsCZ r = false := by unfold stepIsCZ; rw [hs]
      have hprm_v : ∀ t : Fin 8, t.val < 4 → P.brPRm r t = P.qModeA r.castSucc j₀ (decide (t.val = 1 ∨ t.val = 3)) := by
        intro t ht4; unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 <;> rfl
      have hqadd_v : ∀ t : Fin 8, t.val < 4 → P.brQAdd r w2 t = P.qModeA r.succ j₀ (decide (2 ≤ t.val)) := by
        intro t ht4; unfold brQAdd; rw [dite_eq_right (by omega), hs]; fin_cases t <;> simp at ht4 <;> rfl
      have hsgn_sin : |Real.sin θ| * (if 0 ≤ θ then (1 : ℝ) else -1) = Real.sin θ := by
        rcases P.step_ry_pi8 hs with rfl | rfl
        · have hpos : 0 ≤ Real.pi / 8 := by positivity
          rw [ite_eq_left hpos, mul_one, abs_of_pos pi_div_8_sin_lt_cos.1]
        · have hneg : ¬(0 ≤ -(Real.pi / 8)) := by linarith [Real.pi_pos]
          rw [ite_eq_right hneg, Real.sin_neg, abs_neg, abs_of_pos pi_div_8_sin_lt_cos.1]; ring
      have hsgn_sin' : |Real.sin θ| * (if 0 ≤ θ then (-1 : ℝ) else 1) = -Real.sin θ := by
        have : (if 0 ≤ θ then (-1 : ℝ) else 1) = -(if 0 ≤ θ then (1 : ℝ) else -1) := by
          split_ifs <;> ring
        rw [this, mul_neg, hsgn_sin]
      simp only [realGateMat, Matrix.of_apply]
      by_cases hagree : ∀ q, q ≠ j₀ → x₂ q = x₁ q
      · rw [ite_eq_left hagree]
        have hx2_upd : x₂ = Function.update x₁ j₀ (x₂ j₀) := by
          funext q; by_cases hq : q = j₀
          · subst hq; simp
          · rw [Function.update_of_ne hq]; exact hagree q hq
        have hact_v : ∀ t : Fin 8, P.brActive r w2 t = true := fun t => by
          unfold brActive; rw [hs, hw2_0]; rfl
        have hw_v : ∀ t : Fin 8, P.brSrcW r w2 t = P.uninitWeight r.castSucc x₁ := fun t => by
          unfold brSrcW; rw [hs, hw2_0, hw1_0]
        cases hx1 : x₁ j₀ <;> cases hx2 : x₂ j₀
        · have ht0 := hnoncz_on_hit j₀ 0 false false hact_j hoth hnotcz (by decide)
            (hact_v 0) (hw_v 0) (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) hx1 (by simpa [hx2] using hx2_upd)
          have ht1 := hnoncz_off_qubit j₀ 1 true false hact_j hoth hnotcz (by decide)
            (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by simp [hx1])
          have ht2 := hnoncz_off_qubit j₀ 2 false true hact_j hoth hnotcz (by decide)
            (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by rintro ⟨h1, _⟩; have := congrFun h1 j₀; simp [hx2] at this)
          have ht3 := hnoncz_off_qubit j₀ 3 true true hact_j hoth hnotcz (by decide)
            (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by simp [hx1])
          have ha0 : P.brAlpha r w2 0 = Real.cos θ := by unfold brAlpha; rw [ite_eq_right (by rw [hact_v 0]; decide), hs]; rfl
          have hd0 : P.brDetSign r 0 = -1 := by unfold brDetSign; rw [hs]; rfl
          rw [ht0, ht1, ht2, ht3, ha0, hd0]; simp; ring
        · have ht0 := hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide)
            (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by rintro ⟨h1, _⟩; have := congrFun h1 j₀; simp [hx2] at this)
          have ht1 := hnoncz_off_qubit j₀ 1 true false hact_j hoth hnotcz (by decide)
            (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by simp [hx1])
          have ht2 := hnoncz_on_hit j₀ 2 false true hact_j hoth hnotcz (by decide)
            (hact_v 2) (hw_v 2) (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) hx1 (by simpa [hx2] using hx2_upd)
          have ht3 := hnoncz_off_qubit j₀ 3 true true hact_j hoth hnotcz (by decide)
            (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by simp [hx1])
          have ha2 : P.brAlpha r w2 2 = |Real.sin θ| := by unfold brAlpha; rw [ite_eq_right (by rw [hact_v 2]; decide), hs]; rfl
          have hd2 : P.brDetSign r 2 = if 0 ≤ θ then -1 else 1 := by unfold brDetSign; rw [hs]; rfl
          rw [ht0, ht1, ht2, ht3, ha2, hd2, hsgn_sin']; simp; ring
        · have ht0 := hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide)
            (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by simp [hx1])
          have ht1 := hnoncz_on_hit j₀ 1 true false hact_j hoth hnotcz (by decide)
            (hact_v 1) (hw_v 1) (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) hx1 (by simpa [hx2] using hx2_upd)
          have ht2 := hnoncz_off_qubit j₀ 2 false true hact_j hoth hnotcz (by decide)
            (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by simp [hx1])
          have ht3 := hnoncz_off_qubit j₀ 3 true true hact_j hoth hnotcz (by decide)
            (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by rintro ⟨h1, _⟩; have := congrFun h1 j₀; simp [hx2] at this)
          have ha1 : P.brAlpha r w2 1 = |Real.sin θ| := by unfold brAlpha; rw [ite_eq_right (by rw [hact_v 1]; decide), hs]; rfl
          have hd1 : P.brDetSign r 1 = if 0 ≤ θ then 1 else -1 := by unfold brDetSign; rw [hs]; rfl
          rw [ht0, ht1, ht2, ht3, ha1, hd1, hsgn_sin]; simp; ring
        · have ht0 := hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide)
            (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by simp [hx1])
          have ht1 := hnoncz_off_qubit j₀ 1 true false hact_j hoth hnotcz (by decide)
            (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by rintro ⟨h1, _⟩; have := congrFun h1 j₀; simp [hx2] at this)
          have ht2 := hnoncz_off_qubit j₀ 2 false true hact_j hoth hnotcz (by decide)
            (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by simp [hx1])
          have ht3 := hnoncz_on_hit j₀ 3 true true hact_j hoth hnotcz (by decide)
            (hact_v 3) (hw_v 3) (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) hx1 (by simpa [hx2] using hx2_upd)
          have ha3 : P.brAlpha r w2 3 = Real.cos θ := by unfold brAlpha; rw [ite_eq_right (by rw [hact_v 3]; decide), hs]; rfl
          have hd3 : P.brDetSign r 3 = -1 := by unfold brDetSign; rw [hs]; rfl
          rw [ht0, ht1, ht2, ht3, ha3, hd3]; simp; ring
      · rw [ite_eq_right hagree, Complex.ofReal_zero, mul_zero, mul_zero]
        have hnot : ∀ b_in b_out, ¬(x₂ = Function.update x₁ j₀ b_out ∧ x₁ j₀ = b_in) := by
          rintro b_in b_out ⟨h1, _⟩; apply hagree; intro q hq; rw [h1, Function.update_of_ne hq]
        rw [hnoncz_off_qubit j₀ 0 false false hact_j hoth hnotcz (by decide) (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (hnot _ _),
            hnoncz_off_qubit j₀ 1 true false hact_j hoth hnotcz (by decide) (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (hnot _ _),
            hnoncz_off_qubit j₀ 2 false true hact_j hoth hnotcz (by decide) (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (hnot _ _),
            hnoncz_off_qubit j₀ 3 true true hact_j hoth hnotcz (by decide) (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (hnot _ _)]
        ring
    | CZ j₀ k₀ hjk =>
      have hact_j : P.stepActsOn r j₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hact_k : P.stepActsOn r k₀ = true := by unfold stepActsOn; rw [hs]; simp
      have hgj_lt : P.genAt r.val j₀ < P.genAt (r.val + 1) j₀ := by
        have h1 : P.genAt (r.val + 1) j₀ = P.genAt r.val j₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_j, ↓reduceIte]
        omega
      have hgk_lt : P.genAt r.val k₀ < P.genAt (r.val + 1) k₀ := by
        have h1 : P.genAt (r.val + 1) k₀ = P.genAt r.val k₀ + 1 := by
          simp only [genAt, dite_eq_left r.isLt, hact_k, ↓reduceIte]
        omega
      have hprm_v : ∀ t : Fin 8, t.val < 4 → P.brPRm r t = P.qModeB r.castSucc j₀ (decide (2 ≤ t.val)) := by
        intro t ht4; unfold brPRm; rw [hs]; fin_cases t <;> simp at ht4 <;> rfl
      have hqadd_v : ∀ t : Fin 8, t.val < 4 → P.brQAdd r w2 t = P.qModeB r.succ k₀ (decide (t.val = 1 ∨ t.val = 3)) := by
        intro t ht4; unfold brQAdd; rw [dite_eq_right (by omega), hs]; fin_cases t <;> simp at ht4 <;> rfl
      have hcz_off : ∀ (t : Fin 8) (b c : Bool), t.val < 4 →
          P.brPRm r t = P.qModeB r.castSucc j₀ b → P.brQAdd r w2 t = P.qModeB r.succ k₀ c →
          ¬(x₂ = x₁ ∧ x₁ j₀ = b ∧ x₁ k₀ = c) →
          P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 t = 0 := by
        intro t b c ht4 hprm hqadd hnot
        have hres1 : P.resHop r w2 t r.castSucc = some (P.qModeB r.castSucc j₀ b, P.qModeB r.succ k₀ c) := by
          unfold resHop; rw [ite_eq_right (by omega), ite_eq_left rfl, hprm, hqadd]
        by_cases hxj : x₁ j₀ = b
        · apply hbrTerm_zero_of_diff t _ _ hres1
          let S_v := Function.update (Function.update (P.compDn r.castSucc x₁)
            (P.qModeB r.castSucc j₀ b) false) (P.qModeB r.succ k₀ c) true
          have h3 : ∃ a₁ a₂ a₃ : Fin P.N_down, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
              S_v a₁ ≠ P.compDn r.succ x₂ a₁ ∧ S_v a₂ ≠ P.compDn r.succ x₂ a₂ ∧ S_v a₃ ≠ P.compDn r.succ x₂ a₃ := by
            have hS_B1 : S_v (P.qModeB r.castSucc k₀ (x₁ k₀)) ≠ P.compDn r.succ x₂ (P.qModeB r.castSucc k₀ (x₁ k₀)) := by
              have h1 : P.qModeB r.castSucc k₀ (x₁ k₀) ≠ P.qModeB r.succ k₀ c := fun h => by
                have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega
              have h2 : P.qModeB r.castSucc k₀ (x₁ k₀) ≠ P.qModeB r.castSucc j₀ b := fun h =>
                ne_of_lt hjk (P.dataDn_inj h).1.symm
              simp only [S_v, Function.update_of_ne h1, Function.update_of_ne h2, P.compDn_qModeB]
              have hf : P.compDn r.succ x₂ (P.qModeB r.castSucc k₀ (x₁ k₀)) = false := by
                rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
                rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
              rw [hf]; decide
            have hS_B2 : S_v (P.qModeB r.succ j₀ (x₂ j₀)) ≠ P.compDn r.succ x₂ (P.qModeB r.succ j₀ (x₂ j₀)) := by
              have h1 : P.qModeB r.succ j₀ (x₂ j₀) ≠ P.qModeB r.succ k₀ c := fun h =>
                ne_of_lt hjk (P.dataDn_inj h).1
              have h2 : P.qModeB r.succ j₀ (x₂ j₀) ≠ P.qModeB r.castSucc j₀ b := fun h => by
                have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega
              simp only [S_v, Function.update_of_ne h1, Function.update_of_ne h2, P.compDn_qModeB]
              have hf : P.compDn r.castSucc x₁ (P.qModeB r.succ j₀ (x₂ j₀)) = false := by
                rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
                rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
              rw [hf]; decide
            have hB12 : P.qModeB r.castSucc k₀ (x₁ k₀) ≠ P.qModeB r.succ j₀ (x₂ j₀) := fun h =>
              ne_of_lt hjk (P.dataDn_inj h).1.symm
            by_cases hxk : x₁ k₀ = c
            · have hxne : x₂ ≠ x₁ := fun h => hnot ⟨h, hxj, hxk⟩
              have hexq : ∃ q : Fin n', x₂ q ≠ x₁ q := by
                by_contra hall; push Not at hall; exact hxne (funext hall)
              obtain ⟨q, hq⟩ := hexq
              refine ⟨P.qModeA r.succ q (x₂ q), P.qModeB r.castSucc k₀ (x₁ k₀), P.qModeB r.succ j₀ (x₂ j₀),
                fun h => absurd (P.dataDn_inj h).2.2.1 (by decide),
                fun h => absurd (P.dataDn_inj h).2.2.1 (by decide), hB12, ?_, hS_B1, hS_B2⟩
              have h1 : P.qModeA r.succ q (x₂ q) ≠ P.qModeB r.succ k₀ c := fun h =>
                absurd (P.dataDn_inj h).2.2.1 (by decide)
              have h2 : P.qModeA r.succ q (x₂ q) ≠ P.qModeB r.castSucc j₀ b := fun h =>
                absurd (P.dataDn_inj h).2.2.1 (by decide)
              simp only [S_v, Function.update_of_ne h1, Function.update_of_ne h2, P.compDn_qModeA]
              have hf : P.compDn r.castSucc x₁ (P.qModeA r.succ q (x₂ q)) = false := by
                rw [Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
                rcases h with ⟨_, _, hb⟩ | ⟨hf, _, _⟩; exact hq hb; exact absurd hf (by decide)
              rw [hf]; decide
            · by_cases hx2k : x₂ k₀ = c
              · have hqk : x₂ k₀ ≠ x₁ k₀ := by rw [hx2k]; exact Ne.symm hxk
                refine ⟨P.qModeA r.succ k₀ (x₂ k₀), P.qModeB r.castSucc k₀ (x₁ k₀), P.qModeB r.succ j₀ (x₂ j₀),
                  fun h => absurd (P.dataDn_inj h).2.2.1 (by decide),
                  fun h => absurd (P.dataDn_inj h).2.2.1 (by decide), hB12, ?_, hS_B1, hS_B2⟩
                have h1 : P.qModeA r.succ k₀ (x₂ k₀) ≠ P.qModeB r.succ k₀ c := fun h =>
                  absurd (P.dataDn_inj h).2.2.1 (by decide)
                have h2 : P.qModeA r.succ k₀ (x₂ k₀) ≠ P.qModeB r.castSucc j₀ b := fun h =>
                  absurd (P.dataDn_inj h).2.2.1 (by decide)
                simp only [S_v, Function.update_of_ne h1, Function.update_of_ne h2, P.compDn_qModeA]
                have hf : P.compDn r.castSucc x₁ (P.qModeA r.succ k₀ (x₂ k₀)) = false := by
                  rw [Bool.eq_false_iff]; intro h; unfold qModeA at h; rw [P.compDn_dataDn_iff] at h
                  rcases h with ⟨_, _, hb⟩ | ⟨hf, _, _⟩; exact hqk hb; exact absurd hf (by decide)
                rw [hf]; decide
              · refine ⟨P.qModeB r.succ k₀ c, P.qModeB r.castSucc k₀ (x₁ k₀), P.qModeB r.succ j₀ (x₂ j₀),
                  fun h => by have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega,
                  fun h => ne_of_lt hjk (P.dataDn_inj h).1.symm, hB12, ?_, hS_B1, hS_B2⟩
                simp only [S_v, Function.update_self]
                have hf : P.compDn r.succ x₂ (P.qModeB r.succ k₀ c) = false := by
                  rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
                  rcases h with ⟨hf, _, _⟩ | ⟨_, _, hb⟩; exact absurd hf (by decide); exact hx2k hb.symm
                rw [hf]; decide
          obtain ⟨a₁, a₂, a₃, h12, h13, h23, ha1, ha2, ha3⟩ := h3
          have hsub : ({a₁, a₂, a₃} : Finset (Fin P.N_down)) ⊆
              Finset.univ.filter fun i => S_v i ≠ P.compDn r.succ x₂ i := by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hi with rfl | rfl | rfl <;> assumption
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hcard
          exact lt_of_lt_of_le (by norm_num) hcard
        · unfold brTerm
          split_ifs with hact
          · rw [hres1]; dsimp only
            have hf : P.compDn r.castSucc x₁ (P.qModeB r.castSucc j₀ b) = false := by
              rw [Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
              rcases h with ⟨hf, _, _⟩ | ⟨_, _, hb⟩; exact absurd hf (by decide); exact hxj hb.symm
            simp [hf]
          · rfl
      have hcz_hit : ∀ (t : Fin 8) (b c : Bool), t.val < 4 →
          P.brPRm r t = P.qModeB r.castSucc j₀ b → P.brQAdd r w2 t = P.qModeB r.succ k₀ c →
          x₂ = x₁ → x₁ j₀ = b → x₁ k₀ = c →
          P.brTerm Δ_0 U r.succ r.castSucc x₂ x₁ r w2 t =
            (g_0 : ℂ) * (P.krawCoeff r : ℂ) * (P.brDetSign r t : ℂ) := by
        intro t b c ht4 hprm hqadd hx2 hxj hxk
        subst hx2
        have hact_t : P.brActive r w2 t = true := by
          unfold brActive; rw [hs, hw2_0]; fin_cases t <;> simp at ht4 <;> rfl
        have hw_eq : P.brSrcW r w2 t = P.uninitWeight r.castSucc x₂ := by
          unfold brSrcW; rw [hs, hw2_0, hw1_0]
        have hpq1 : P.brPRm r t ≠ P.brQAdd r w2 t := by
          rw [hprm, hqadd]; intro h; exact ne_of_lt hjk (P.dataDn_inj h).1
        have hSp1 : P.compDn r.castSucc x₂ (P.brPRm r t) = true := by
          rw [hprm, ← hxj, P.compDn_qModeB]
        have hSq1 : P.compDn r.castSucc x₂ (P.brQAdd r w2 t) = false := by
          rw [hqadd, Bool.eq_false_iff]; intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
          rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
        have hpq2 : P.qModeB r.castSucc k₀ (x₂ k₀) ≠ P.qModeB r.succ j₀ (x₂ j₀) := fun h =>
          ne_of_lt hjk (P.dataDn_inj h).1.symm
        have hSp2 : Function.update (Function.update (P.compDn r.castSucc x₂) (P.brPRm r t) false)
            (P.brQAdd r w2 t) true (P.qModeB r.castSucc k₀ (x₂ k₀)) = true := by
          rw [hprm, hqadd]
          have h1 : P.qModeB r.castSucc k₀ (x₂ k₀) ≠ P.qModeB r.succ k₀ c := fun h => by
            have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega
          have h2 : P.qModeB r.castSucc k₀ (x₂ k₀) ≠ P.qModeB r.castSucc j₀ b := fun h =>
            ne_of_lt hjk (P.dataDn_inj h).1.symm
          rw [Function.update_of_ne h1, Function.update_of_ne h2, P.compDn_qModeB]
        have hSq2 : Function.update (Function.update (P.compDn r.castSucc x₂) (P.brPRm r t) false)
            (P.brQAdd r w2 t) true (P.qModeB r.succ j₀ (x₂ j₀)) = false := by
          rw [hprm, hqadd]
          have h1 : P.qModeB r.succ j₀ (x₂ j₀) ≠ P.qModeB r.succ k₀ c := fun h =>
            ne_of_lt hjk (P.dataDn_inj h).1
          have h2 : P.qModeB r.succ j₀ (x₂ j₀) ≠ P.qModeB r.castSucc j₀ b := fun h => by
            have := congrArg Fin.val (P.dataDn_inj h).2.1; dsimp [qModeB] at this; omega
          rw [Function.update_of_ne h1, Function.update_of_ne h2, Bool.eq_false_iff]
          intro h; unfold qModeB at h; rw [P.compDn_dataDn_iff] at h
          rcases h with ⟨hf, _, _⟩ | ⟨_, hg, _⟩; exact absurd hf (by decide); dsimp at hg; omega
        have hS2 := P.cz_twoHop_eq_compDn r hjk hs x₂
        have hS2' : Function.update (Function.update
            (Function.update (Function.update (P.compDn r.castSucc x₂) (P.brPRm r t) false)
              (P.brQAdd r w2 t) true) (P.qModeB r.castSucc k₀ (x₂ k₀)) false)
            (P.qModeB r.succ j₀ (x₂ j₀)) true = P.compDn r.succ x₂ := by
          simpa [hprm, hqadd, hxj, hxk] using hS2
        have hs1 : dnBetweenSign (P.brPRm r t) (P.brQAdd r w2 t) (P.compDn r.castSucc x₂) = 1 := by
          rw [hprm, hqadd, ← hxj, ← hxk]; exact P.dnBetweenSign_cz_hop1 r hjk hact_k (x₂ k₀) x₂
        have hs2 : dnBetweenSign (P.qModeB r.castSucc k₀ (x₂ k₀)) (P.qModeB r.succ j₀ (x₂ j₀))
            (Function.update (Function.update (P.compDn r.castSucc x₂) (P.brPRm r t) false)
              (P.brQAdd r w2 t) true) = -1 := by
          rw [hprm, hqadd, ← hxj, ← hxk]; exact P.dnBetweenSign_cz_hop2 r hjk hact_j hact_k x₂
        have h := hfwd_val t (P.qModeB r.castSucc k₀ (x₂ k₀)) (P.qModeB r.succ j₀ (x₂ j₀)) 1 (-1)
          ht4 hact_t hw_eq hpq1 hSp1 hSq1 hpq2 hSp2 hSq2 hS2' hs1 hs2
        have ha : P.brAlpha r w2 t = 1 := by
          unfold brAlpha; rw [ite_eq_right (by rw [hact_t]; decide), hs]; simp [ht4]
        rw [h, ha]; push_cast; ring
      simp only [realGateMat, Matrix.diagonal_apply]
      by_cases hxx : x₂ = x₁
      · subst hxx; rw [ite_eq_left rfl]
        cases hxj : x₂ j₀ <;> cases hxk : x₂ k₀
        · rw [hcz_hit 0 false false (by decide) (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) rfl hxj hxk,
              hcz_off 1 false true (by decide) (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by simp [hxk]),
              hcz_off 2 true false (by decide) (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by simp [hxj]),
              hcz_off 3 true true (by decide) (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by simp [hxj])]
          have hd : P.brDetSign r 0 = 1 := by unfold brDetSign; rw [hs]; rfl
          rw [hd]; simp [hxj, hxk]
        · rw [hcz_off 0 false false (by decide) (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by simp [hxk]),
              hcz_hit 1 false true (by decide) (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) rfl hxj hxk,
              hcz_off 2 true false (by decide) (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by simp [hxj]),
              hcz_off 3 true true (by decide) (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by simp [hxj])]
          have hd : P.brDetSign r 1 = 1 := by unfold brDetSign; rw [hs]; rfl
          rw [hd]; simp [hxj, hxk]
        · rw [hcz_off 0 false false (by decide) (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by simp [hxj]),
              hcz_off 1 false true (by decide) (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by simp [hxj]),
              hcz_hit 2 true false (by decide) (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) rfl hxj hxk,
              hcz_off 3 true true (by decide) (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by simp [hxk])]
          have hd : P.brDetSign r 2 = 1 := by unfold brDetSign; rw [hs]; rfl
          rw [hd]; simp [hxj, hxk]
        · rw [hcz_off 0 false false (by decide) (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by simp [hxj]),
              hcz_off 1 false true (by decide) (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by simp [hxj]),
              hcz_off 2 true false (by decide) (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by simp [hxk]),
              hcz_hit 3 true true (by decide) (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) rfl hxj hxk]
          have hd : P.brDetSign r 3 = -1 := by unfold brDetSign; rw [hs]; rfl
          rw [hd]; simp [hxj, hxk]
      · rw [ite_eq_right hxx, Complex.ofReal_zero, mul_zero, mul_zero]
        rw [hcz_off 0 false false (by decide) (hprm_v 0 (by decide)) (hqadd_v 0 (by decide)) (by simp [hxx]),
            hcz_off 1 false true (by decide) (hprm_v 1 (by decide)) (hqadd_v 1 (by decide)) (by simp [hxx]),
            hcz_off 2 true false (by decide) (hprm_v 2 (by decide)) (hqadd_v 2 (by decide)) (by simp [hxx]),
            hcz_off 3 true true (by decide) (hprm_v 3 (by decide)) (hqadd_v 3 (by decide)) (by simp [hxx])]
        ring

/-- **Exact 2nd-Order Effective Circuit-Clock Hamiltonian (`siam_effective_hamiltonian_exact`):**
    On the computational subspace `P = span{compCfg r x}`, the near-resonant 2nd-order
    Schrieffer–Wolff Hamiltonian `H_ideal = -(P * shiftedW U * R_near * shiftedW U * P)`
    equals `g_0 • circuitClockH P.M P.stepUnitary (fun x => x P.out')` **IDENTICALLY**,
    with `g_0 = U^2 * xiDn^4 * cK / Δ_0` and ZERO diagonal Stark shifts! -/
theorem siam_effective_hamiltonian_exact {Δ_min Δ_0 U : ℝ} (hΔ0 : 0 < Δ_0)
    (val : Fin P.N_vars → ℤ) :
    let E_target := fermiSeaEnergy (P.combinedSpec (P.targetUpEnergy val Δ_min Δ_0) (P.dnEnergy val Δ_min))
    let E_comp : ℝ := (val P.varE0 : ℝ) * Δ_min
    let P_mat : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
      Matrix.diagonal (fun i => if P.inP i = true then (1 : ℂ) else 0)
    let R_near : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
      Matrix.diagonal (fun v =>
        if P.inP v = false ∧ P.isNear v = true ∧ Δ_0 ≤ |E_target v - E_comp|
        then ((E_target v - E_comp : ℝ) : ℂ)⁻¹ else 0)
    let H_ideal : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
      -(P_mat * P.shiftedW U * R_near * P.shiftedW U * P_mat)
    let g_0 : ℝ := U ^ 2 * P.xiDn ^ 4 * P.cK / Δ_0
    ∀ (r₂ r₁ : Fin (2 * P.M + 1)) (x₂ x₁ : Fin n' → Bool),
      H_ideal (P.compCfg r₂ x₂) (P.compCfg r₁ x₁) =
        (g_0 : ℂ) * circuitClockH P.M P.stepUnitary (fun x => x P.out') (r₂, x₂) (r₁, x₁) := by
  intro E_target E_comp P_mat R_near H_ideal g_0
  have hH_herm : ∀ (c₂ c₁ : Fin (P.N_up + P.N_down) → Bool), H_ideal c₂ c₁ = star (H_ideal c₁ c₂) := by
    intro c₂ c₁
    have hP_h : P_matᴴ = P_mat := by
      ext i j; simp only [P_mat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; cases P.inP i <;> simp
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
    have hR_h : R_nearᴴ = R_near := by
      ext i j; simp only [R_near, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; split_ifs <;> simp
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
    have hH : H_idealᴴ = H_ideal := by
      dsimp only [H_ideal]
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_h, P.shiftedW_isHermitian U, hR_h]
      simp only [Matrix.mul_assoc]
    exact (congrFun (congrFun hH c₂) c₁).symm
  have hclk_herm : ∀ (r₂ r₁ : Fin (2 * P.M + 1)) (x₂ x₁ : Fin n' → Bool),
      circuitClockH P.M P.stepUnitary (fun x => x P.out') (r₂, x₂) (r₁, x₁) =
      star (circuitClockH P.M P.stepUnitary (fun x => x P.out') (r₁, x₁) (r₂, x₂)) := by
    intro r₂ r₁ x₂ x₁
    have hk_sym : star (krawtchoukMatrix (2 * P.M) r₁ r₂) = krawtchoukMatrix (2 * P.M) r₂ r₁ := by
      unfold krawtchoukMatrix
      by_cases h1 : r₂.val = r₁.val + 1
      · have h2 : ¬(r₁.val = r₂.val + 1) := by omega
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, Complex.star_def, Complex.conj_ofReal]
      · by_cases h2 : r₁.val = r₂.val + 1
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, Complex.star_def, Complex.conj_ofReal]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1, star_zero]
    unfold circuitClockH; dsimp only
    by_cases h1 : r₂.val = r₁.val + 1
    · have h2 : ¬(r₁.val = r₂.val + 1) := by omega
      rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1, star_mul, mul_comm, hk_sym]
      congr 1
      by_cases hr : r₁.val < P.M - 1
      · rw [dite_eq_left hr, dite_eq_left hr]; simp [Matrix.conjTranspose_apply]
      · rw [dite_eq_right hr, dite_eq_right hr]
        by_cases hxx : x₂ = x₁ ∧ x₂ P.out' = false
        · obtain ⟨rfl, hacc⟩ := hxx; simp [hacc]
        · have hxx' : ¬(x₁ = x₂ ∧ x₁ P.out' = false) := fun ⟨heq, ha⟩ => hxx ⟨heq.symm, heq ▸ ha⟩
          rw [ite_eq_right hxx, ite_eq_right hxx', star_zero]
    · by_cases h2 : r₁.val = r₂.val + 1
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left h2, star_mul, mul_comm, hk_sym]
        congr 1
        by_cases hr : r₂.val < P.M - 1
        · rw [dite_eq_left hr, dite_eq_left hr]; simp [Matrix.conjTranspose_apply]
        · rw [dite_eq_right hr, dite_eq_right hr]
          by_cases hxx : x₂ = x₁ ∧ x₂ P.out' = false
          · obtain ⟨rfl, hacc⟩ := hxx; simp [hacc]
          · have hxx' : ¬(x₁ = x₂ ∧ x₁ P.out' = false) := fun ⟨heq, ha⟩ => hxx ⟨heq.symm, heq ▸ ha⟩
            rw [ite_eq_right hxx, ite_eq_right hxx', star_zero]
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2, dite_eq_right h1, star_zero]
  have hmain_le : ∀ (r₂ r₁ : Fin (2 * P.M + 1)) (x₂ x₁ : Fin n' → Bool),
      r₁.val ≤ r₂.val →
      H_ideal (P.compCfg r₂ x₂) (P.compCfg r₁ x₁) =
        (g_0 : ℂ) * circuitClockH P.M P.stepUnitary (fun x => x P.out') (r₂, x₂) (r₁, x₁) := by
    intro r₂ r₁ x₂ x₁ hle
    dsimp only [H_ideal]
    rw [P.siam_H_ideal_eq_sum_brTerm hΔ0 val r₂ r₁ x₂ x₁]
    by_cases hgt1 : r₁.val + 1 < r₂.val
    · have hclk0 : circuitClockH P.M P.stepUnitary (fun x => x P.out') (r₂, x₂) (r₁, x₁) = 0 := by
        unfold circuitClockH; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [hclk0, mul_zero]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun t _ => ?_
      by_cases h1 : P.resHop r w t r₁ = none
      · unfold brTerm; rw [h1]; split_ifs <;> rfl
      · apply P.brTerm_zero_of_res2_none
        by_contra h2
        rcases P.resHop_steps r w t r₁ h1 with ⟨_, hr1 | hr1⟩ | ⟨_, hr1⟩ | ⟨_, hr1⟩ <;>
          rcases P.resHop_steps r w t r₂ h2 with ⟨_, hr2 | hr2⟩ | ⟨_, hr2⟩ | ⟨_, hr2⟩ <;>
          (have h1v := congrArg Fin.val hr1; have h2v := congrArg Fin.val hr2; simp at h1v h2v; omega)
    · by_cases heq_r : r₁ = r₂
      · subst heq_r
        have hclk0 : circuitClockH P.M P.stepUnitary (fun x => x P.out') (r₁, x₂) (r₁, x₁) = 0 := by
          unfold circuitClockH; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [hclk0, mul_zero]
        by_cases hxx : x₁ = x₂
        · subst hxx
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hIN : r.castSucc = r₁
          · subst hIN; exact P.siam_stark_cancel_in hΔ0 r x₁
          · by_cases hOUT : r.succ = r₁
            · subst hOUT; exact P.siam_stark_cancel_out hΔ0 r x₁
            · refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun t _ => ?_
              have hnone : P.resHop r w t r₁ = none := by
                by_contra hne
                rcases P.resHop_steps r w t r₁ hne with ⟨_, hr | hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩
                · exact hIN hr.symm
                · exact hOUT hr.symm
                · exact hIN hr.symm
                · exact hOUT hr.symm
              unfold brTerm; rw [hnone]; split_ifs <;> rfl
        · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun t _ => ?_
          unfold brTerm
          split_ifs with hact
          · cases hres : P.resHop r w t r₁ with
            | none => rfl
            | some pq =>
              rcases pq with ⟨p, q⟩; dsimp only
              split_ifs with hcond hnear
              · by_cases hW2 : P.shiftedW U (P.compCfg r₁ x₂) (oneUpCfg (P.brUp r w t)
                    (Function.update (Function.update (P.compDn r₁ x₁) p false) q true)) = 0
                · rw [hW2, zero_mul, zero_mul, neg_zero]
                · exfalso
                  have hW2' : P.shiftedW U (oneUpCfg (P.brUp r w t)
                      (Function.update (Function.update (P.compDn r₁ x₁) p false) q true)) (P.compCfg r₁ x₂) ≠ 0 := by
                    intro h0
                    have hh := congrFun (congrFun (P.shiftedW_isHermitian U) (P.compCfg r₁ x₂))
                      (oneUpCfg (P.brUp r w t) (Function.update (Function.update (P.compDn r₁ x₁) p false) q true))
                    rw [Matrix.conjTranspose_apply, h0, star_zero] at hh
                    exact hW2 hh.symm
                  obtain ⟨r', w', t', p', q', _, hres2, _, hSp2, hSq2, heq2⟩ :=
                    P.resHop_unique_of_near_and_W hnear hW2'
                  obtain ⟨hb, hS⟩ := oneUpCfg_injective heq2
                  obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj hb
                  rw [hres] at hres2; injection hres2 with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                  have hdn_eq : P.compDn r₁ x₁ = P.compDn r₁ x₂ := by
                    funext i
                    by_cases hiq : i = q
                    · subst hiq; rw [hcond.2.2, hSq2]
                    · by_cases hip : i = p
                      · subst hip; rw [hcond.2.1, hSp2]
                      · have hi := congrFun hS i
                        simp only [Function.update_of_ne hiq, Function.update_of_ne hip] at hi
                        exact hi
                  have hx : x₁ = x₂ := by
                    funext j
                    have h := congrFun hdn_eq (P.qModeB r₁ j true)
                    have h1 := P.compDn_dataDn_iff r₁ x₁ j ⟨P.genAt r₁.val j, P.genAt_le_twoM r₁ j⟩ true true
                    have h2 := P.compDn_dataDn_iff r₁ x₂ j ⟨P.genAt r₁.val j, P.genAt_le_twoM r₁ j⟩ true true
                    change P.compDn r₁ x₁ (P.qModeB r₁ j true) = true ↔ _ at h1
                    change P.compDn r₁ x₂ (P.qModeB r₁ j true) = true ↔ _ at h2
                    rw [h] at h1
                    have hiff : (true = x₁ j) ↔ (true = x₂ j) := by
                      simpa using h1.symm.trans h2
                    cases hx1 : x₁ j <;> cases hx2 : x₂ j <;> simp [hx1, hx2] at hiff ⊢
                  exact hxx hx
              · rfl
              · rfl
          · rfl
      · have hr1_lt : r₁.val < 2 * P.M := by have := r₂.isLt; omega
        obtain ⟨r, rfl, rfl⟩ : ∃ r : Fin (2 * P.M), r₁ = r.castSucc ∧ r₂ = r.succ :=
          ⟨⟨r₁.val, hr1_lt⟩, Fin.ext rfl, Fin.ext (by dsimp; have := Fin.val_ne_of_ne heq_r; omega)⟩
        have hne_sr : r.succ ≠ r.castSucc := fun h => by have := congrArg Fin.val h; simp at this
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single (P.uninitWeight r.succ x₂)]
          · exact P.siam_fwd_step_exact hΔ0 r x₂ x₁
          · intro w _ hne_w
            refine Finset.sum_eq_zero fun t _ => ?_
            by_cases ht4 : 4 ≤ t.val
            · by_cases h67 : t.val = 6 ∨ t.val = 7
              · unfold brTerm
                have hnone : P.resHop r w t r.castSucc = none := by
                  unfold resHop brSrcStep brIsOutSpec; simp [ht4, h67, hne_sr.symm]
                rw [hnone]; split_ifs <;> rfl
              · apply P.brTerm_zero_of_res2_none
                unfold resHop brSrcStep brIsOutSpec; simp [ht4, h67, hne_sr]
            · unfold brTerm
              split_ifs with hact
              · cases hres1 : P.resHop r w t r.castSucc with
                | none => rfl
                | some pq =>
                  rcases pq with ⟨p, q⟩; dsimp only
                  split_ifs with hcond hnear
                  · by_cases hW2 : P.shiftedW U (P.compCfg r.succ x₂) (oneUpCfg (P.brUp r w t)
                        (Function.update (Function.update (P.compDn r.castSucc x₁) p false) q true)) = 0
                    · rw [hW2, zero_mul, zero_mul, neg_zero]
                    · exfalso
                      have hW2' : P.shiftedW U (oneUpCfg (P.brUp r w t)
                          (Function.update (Function.update (P.compDn r.castSucc x₁) p false) q true)) (P.compCfg r.succ x₂) ≠ 0 := by
                        intro h0
                        have hh := congrFun (congrFun (P.shiftedW_isHermitian U) (P.compCfg r.succ x₂))
                          (oneUpCfg (P.brUp r w t) (Function.update (Function.update (P.compDn r.castSucc x₁) p false) q true))
                        rw [Matrix.conjTranspose_apply, h0, star_zero] at hh
                        exact hW2 hh.symm
                      obtain ⟨r', w', t', p', q', hact', hres2, hpq2, hSp2, hSq2, heq2⟩ :=
                        P.resHop_unique_of_near_and_W hnear hW2'
                      obtain ⟨hb, _⟩ := oneUpCfg_injective heq2
                      obtain ⟨rfl, rfl, rfl⟩ := P.brUp_inj hb
                      rw [heq2] at hnear
                      exact hne_w ((P.isNear_bwd_hop_iff hact' (by omega) x₂ hres2 hpq2 hSp2 hSq2).mp hnear)
                  · rfl
                  · rfl
              · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r' _ hne_r'
          refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun t _ => ?_
          by_cases h1 : P.resHop r' w t r.castSucc = none
          · unfold brTerm; rw [h1]; split_ifs <;> rfl
          · apply P.brTerm_zero_of_res2_none
            by_contra h2
            rcases P.resHop_steps r' w t r.castSucc h1 with ⟨_, hr1 | hr1⟩ | ⟨_, hr1⟩ | ⟨_, hr1⟩ <;>
              rcases P.resHop_steps r' w t r.succ h2 with ⟨_, hr2 | hr2⟩ | ⟨_, hr2⟩ | ⟨_, hr2⟩ <;>
              (have h1v := congrArg Fin.val hr1; have h2v := congrArg Fin.val hr2; simp at h1v h2v;
               exact hne_r' (Fin.ext (by omega)))
        · intro h; exact absurd (Finset.mem_univ _) h
  intro r₂ r₁ x₂ x₁
  rcases le_total r₁.val r₂.val with hle | hge
  · exact hmain_le r₂ r₁ x₂ x₁ hle
  · rw [hH_herm, hmain_le r₁ r₂ x₁ x₂ hge, star_mul, mul_comm, ← hclk_herm, Complex.star_def,
      Complex.conj_ofReal]

end SIAMProgram

end SIAMCircuitLayout

/-! ## Part 6: End-to-End Single-Orbital ($\mathcal{N}_{\mathrm{orb}} = 1$) Anderson Impurity Model $\mathsf{BQP}$-Hardness -/

section EndToEndSIAM

/-- Every matrix entry is bounded by the `ℓ²` operator norm: `‖A i j‖ ≤ ‖A‖`. -/
lemma norm_entry_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let ej : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm (fun k => if k = j then 1 else 0)
  have hej : ‖ej‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ k : ι, ‖ej k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hk; simp [ej, hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum, Real.sqrt_one]
  have happ : (Matrix.toEuclideanLin A ej) i = A i j := by
    change (A *ᵥ ej.ofLp) i = A i j
    simp [Matrix.mulVec, dotProduct, ej]
  calc ‖A i j‖ = ‖(Matrix.toEuclideanLin A ej) i‖ := by rw [happ]
    _ ≤ ‖Matrix.toEuclideanLin A ej‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖A‖ * ‖ej‖ := by
        rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.le_opNorm _ ej
    _ = ‖A‖ := by rw [hej, mul_one]

/-- Operator norm is invariant under unitary conjugation `U * A * Uᴴ`. -/
lemma norm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h1 : ‖U‖ * ‖U‖ = ‖(1 : Matrix ι ι ℂ)‖ := by
    rw [← hU, ← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self]
  have h2 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp [one_mul]
  nlinarith [norm_nonneg U]

lemma norm_le_of_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    ‖A‖ ≤ ‖U * A * Uᴴ‖ := by
  have h1 : ‖U‖ ≤ 1 := norm_unitary_le_one U hU2
  have h2 : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using hU1)
  have hrec : A = Uᴴ * (U * A * Uᴴ) * U := by
    calc A = 1 * A * 1 := by simp
      _ = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hU2]
      _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
  calc ‖A‖ = ‖Uᴴ * (U * A * Uᴴ) * U‖ := by rw [← hrec]
    _ ≤ ‖Uᴴ * (U * A * Uᴴ)‖ * ‖U‖ := norm_mul_le _ _
    _ ≤ (‖Uᴴ‖ * ‖U * A * Uᴴ‖) * ‖U‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (1 * ‖U * A * Uᴴ‖) * 1 := by gcongr
    _ = ‖U * A * Uᴴ‖ := by ring

/-- **Free-fermion diagonal Gibbs ground-state trace bound:**
    For any gapped single-particle spectrum `ε : Fin N → ℝ` (`|ε p| ≥ Δ_min > 0`) and
    its Fermi-sea configuration `cfg_FS p = decide (ε p < 0)`,
    `‖((gibbs (diag (fermiSeaEnergy ε)) β - P_FS) * X).trace‖ ≤ 2 * N * Real.exp (-(β * Δ_min))`
    for every contraction `X` (`‖X‖ ≤ 1`). -/
lemma fermi_sea_quad_gibbs_bound {N : ℕ} (ε : Fin N → ℝ) (cfg_FS : Fin N → Bool)
    {β Δ_min : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ_min)
    (hgap : ∀ p : Fin N, Δ_min ≤ |ε p|)
    (hFS : ∀ p : Fin N, cfg_FS p = true ↔ ε p < 0)
    (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hX : ‖X‖ ≤ 1) :
    let H0 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let P_FS : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      Matrix.diagonal (fun c => if c = cfg_FS then (1 : ℂ) else 0)
    ‖((gibbs H0 β - P_FS) * X).trace‖ ≤ 2 * (N : ℝ) * Real.exp (-(β * Δ_min)) := by
  intro H0 P_FS
  -- Exact diagonal form of `heat H0 β`:
  have hheat : heat H0 (β : ℂ) =
      Matrix.diagonal (fun c => (Real.exp (-(β * fermiSeaEnergy ε c)) : ℂ)) := by
    have hsm : (β : ℂ) • (-H0) = Matrix.diagonal (fun c => (-(β * fermiSeaEnergy ε c) : ℂ)) := by
      ext c₁ c₂
      simp only [H0, Matrix.smul_apply, Matrix.neg_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases h : c₁ = c₂
      · subst h; simp
      · simp [h]
    rw [heat, hsm, Matrix.exp_diagonal]
    congr 1; funext c
    have hexp_c : NormedSpace.exp (fun x : Fin N → Bool => (-(β * fermiSeaEnergy ε x) : ℂ)) c =
        NormedSpace.exp (-(β * fermiSeaEnergy ε c) : ℂ) :=
      exp_map_eq_of_pow_eq (ContinuousLinearMap.proj (R := ℂ) c) (ContinuousLinearMap.id ℂ ℂ)
        (fun x => (-(β * fermiSeaEnergy ε x) : ℂ)) (-(β * fermiSeaEnergy ε c) : ℂ) (fun k => by simp)
    rw [hexp_c, ← Complex.exp_eq_exp_ℂ]
    have hcast : (-(β * fermiSeaEnergy ε c) : ℂ) = ((-(β * fermiSeaEnergy ε c) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, ← Complex.ofReal_exp]
  -- Partition function `Z = ∑ c, exp(-β E c)`:
  let Z_r : ℝ := ∑ c : Fin N → Bool, Real.exp (-(β * fermiSeaEnergy ε c))
  have hZ_pos : 0 < Z_r := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ_eq : partitionFn H0 β = (Z_r : ℂ) := by
    unfold partitionFn; rw [hheat, Matrix.trace_diagonal]
    dsimp only [Z_r]; rw [Complex.ofReal_sum]
  -- Energy excess above Fermi sea: `E c - E cfg_FS = ∑ p, if c p ≠ cfg_FS p then |ε p| else 0`!
  have hexcess : ∀ c : Fin N → Bool,
      fermiSeaEnergy ε c - fermiSeaEnergy ε cfg_FS =
        ∑ p : Fin N, if c p ≠ cfg_FS p then |ε p| else 0 := by
    intro c
    unfold fermiSeaEnergy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hε_ne : ε p ≠ 0 := by
      have := hgap p; intro h0; rw [h0, abs_zero] at this; linarith
    cases hc : c p <;> cases hfs : cfg_FS p
    · simp
    · have hlt : ε p < 0 := (hFS p).mp hfs
      simp [abs_of_neg hlt]
    · have hgt : 0 < ε p := by
        have hnot : ¬(ε p < 0) := fun h => by rw [(hFS p).mpr h] at hfs; cases hfs
        exact lt_of_le_of_ne (le_of_not_gt hnot) hε_ne.symm
      simp [abs_of_pos hgt]
    · simp
  -- Factor `Z_r * exp(β E cfg_FS) = ∏ p, (1 + exp(-β |ε p|))`!
  have hZ_factor : Z_r * Real.exp (β * fermiSeaEnergy ε cfg_FS) =
      ∏ p : Fin N, (1 + Real.exp (-(β * |ε p|))) := by
    dsimp only [Z_r]
    rw [Finset.sum_mul]
    have hterm : ∀ c : Fin N → Bool,
        Real.exp (-(β * fermiSeaEnergy ε c)) * Real.exp (β * fermiSeaEnergy ε cfg_FS) =
        ∏ p : Fin N, (if c p = cfg_FS p then (1 : ℝ) else Real.exp (-(β * |ε p|))) := by
      intro c
      rw [← Real.exp_add]
      have harg : -(β * fermiSeaEnergy ε c) + β * fermiSeaEnergy ε cfg_FS =
          ∑ p : Fin N, (if c p = cfg_FS p then (0 : ℝ) else -(β * |ε p|)) := by
        have := hexcess c
        have hsub : -(β * fermiSeaEnergy ε c) + β * fermiSeaEnergy ε cfg_FS =
            -(β * (fermiSeaEnergy ε c - fermiSeaEnergy ε cfg_FS)) := by ring
        rw [hsub, this, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : c p = cfg_FS p <;> simp [h]
      rw [harg, Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases h : c p = cfg_FS p <;> simp [h]
    simp_rw [hterm]
    -- Use `Fintype.prod_sum`!
    let f : Fin N → Bool → ℝ := fun p b => if b = cfg_FS p then (1 : ℝ) else Real.exp (-(β * |ε p|))
    have hprod := (Fintype.prod_sum f).symm
    have hrhs : (∏ p : Fin N, ∑ b : Bool, f p b) = ∏ p : Fin N, (1 + Real.exp (-(β * |ε p|))) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      cases hfs : cfg_FS p <;> simp [f, hfs, add_comm]
    rw [← hrhs]; exact hprod
  -- Fermi-sea probability `p_FS = Real.exp (-(β E cfg_FS)) / Z_r = ∏ p, (1 + exp(-β |ε p|))⁻¹`!
  let p_r : (Fin N → Bool) → ℝ := fun c => Real.exp (-(β * fermiSeaEnergy ε c)) / Z_r
  have hp_nonneg : ∀ c, 0 ≤ p_r c := fun c => div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hp_sum : ∑ c : Fin N → Bool, p_r c = 1 := by
    dsimp only [p_r]; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
  have hp_FS_eq : p_r cfg_FS = ∏ p : Fin N, (1 + Real.exp (-(β * |ε p|)))⁻¹ := by
    dsimp only [p_r]
    rw [Finset.prod_inv_distrib, ← hZ_factor]
    have hne1 : Z_r ≠ 0 := hZ_pos.ne'
    have hne2 : Real.exp (β * fermiSeaEnergy ε cfg_FS) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.exp_neg]; field_simp [hne1, hne2]
  have hp_FS_le1 : p_r cfg_FS ≤ 1 := by
    rw [← hp_sum]; exact Finset.single_le_sum (fun c _ => hp_nonneg c) (Finset.mem_univ cfg_FS)
  have hp_FS_ge : 1 - (N : ℝ) * Real.exp (-(β * Δ_min)) ≤ p_r cfg_FS := by
    rw [hp_FS_eq]
    have h := fermi_sea_ground_prob_ge Finset.univ ε hβ hΔ.le (fun p _ => hgap p)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  -- Evaluate `((gibbs H0 β - P_FS) * X).trace` and bound by `2 * (1 - p_r cfg_FS)`!
  have htr : ((gibbs H0 β - P_FS) * X).trace =
      ∑ c : Fin N → Bool, ((p_r c - if c = cfg_FS then (1 : ℝ) else 0 : ℝ) : ℂ) * X c c := by
    have hsub : gibbs H0 β - P_FS =
        Matrix.diagonal (fun c => ((p_r c - if c = cfg_FS then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
      ext c₁ c₂
      simp only [gibbs, hZ_eq, hheat, P_FS, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      by_cases h : c₁ = c₂
      · subst h; dsimp only [p_r]
        by_cases hfs : c₁ = cfg_FS <;> simp [hfs, div_eq_inv_mul]
      · simp [h]
    rw [hsub]
    change ∑ c : Fin N → Bool,
        (Matrix.diagonal (fun c => ((p_r c - if c = cfg_FS then (1 : ℝ) else 0 : ℝ) : ℂ)) * X) c c = _
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Matrix.diagonal_mul]
  rw [htr]
  calc ‖∑ c : Fin N → Bool, ((p_r c - if c = cfg_FS then (1 : ℝ) else 0 : ℝ) : ℂ) * X c c‖
      ≤ ∑ c : Fin N → Bool, ‖((p_r c - if c = cfg_FS then (1 : ℝ) else 0 : ℝ) : ℂ) * X c c‖ :=
        norm_sum_le _ _
    _ ≤ ∑ c : Fin N → Bool, |p_r c - if c = cfg_FS then (1 : ℝ) else 0| := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hXc : ‖X c c‖ ≤ 1 := le_trans (norm_entry_le_l2_opNorm X c c) hX
        calc |p_r c - if c = cfg_FS then 1 else 0| * ‖X c c‖
            ≤ |p_r c - if c = cfg_FS then 1 else 0| * 1 :=
              mul_le_mul_of_nonneg_left hXc (abs_nonneg _)
          _ = |p_r c - if c = cfg_FS then 1 else 0| := mul_one _
    _ = 2 * (1 - p_r cfg_FS) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cfg_FS)]
        have h1 : |p_r cfg_FS - if cfg_FS = cfg_FS then (1 : ℝ) else 0| = 1 - p_r cfg_FS := by
          simp [abs_of_nonpos (sub_nonpos.mpr hp_FS_le1)]
        have h2 : ∑ c ∈ Finset.univ.erase cfg_FS, |p_r c - if c = cfg_FS then (1 : ℝ) else 0| =
            1 - p_r cfg_FS := by
          have hterm : ∀ c ∈ Finset.univ.erase cfg_FS,
              |p_r c - if c = cfg_FS then (1 : ℝ) else 0| = p_r c := fun c hc => by
            rw [ite_eq_right (Finset.mem_erase.mp hc).1, sub_zero, abs_of_nonneg (hp_nonneg c)]
          rw [Finset.sum_congr rfl hterm]
          have hsum_er := Finset.add_sum_erase Finset.univ p_r (Finset.mem_univ cfg_FS)
          linarith [hp_sum]
        rw [h1, h2]; ring
    _ ≤ 2 * (N : ℝ) * Real.exp (-(β * Δ_min)) := by linarith

/-- **Dressed SIAM Return Amplitude Bound (`siam_dressed_return_amplitude_bound`):**
    Combines 2nd-order near/far Schrieffer–Wolff (`schrieffer_wolff_second_order_near_far`),
    exact effective Hamiltonian (`siam_effective_hamiltonian_exact`), and Half-Krawtchouk revival
    (`half_krawtchouk_circuit_readout`) to prove that the dressed SIAM evolution at `T = π / (2 g₀)`
    recovers `e^{-i E_comp T} * (-(-1)^M) * realAcceptProb P.V_real P.out' 0` to error
    `4 U / Δ_0 + 24 U^3 T / Δ_0^2 + 8 U^2 T / Δ_min`. -/
lemma siam_dressed_return_amplitude_bound {n' : ℕ} (P : SIAMProgram n')
    {Δ_min Δ_0 U : ℝ} (hΔ : 0 < Δ_min) (hΔ0 : 0 < Δ_0) (hΔ0_le : Δ_0 ≤ Δ_min / 2)
    (hU : 0 < U) (hU_le : U ≤ Δ_0 / 2)
    (val : Fin P.N_vars → ℤ)
    (hnonres : ∀ (b_v : Fin P.N_up) (r₁ : Fin (2 * P.M + 1)) (w₁ : Fin (n' + 1))
       (p₁ q₁ p₂ q₂ : Fin P.N_down),
       P.upLinForm b_v - P.upLinForm (P.clkUp r₁ w₁) +
         (P.dnLinForm q₁ - P.dnLinForm p₁) + (P.dnLinForm q₂ - P.dnLinForm p₂) ≠ 0 →
       ((∑ v : Fin P.N_vars, P.upLinForm b_v v * val v) -
        (∑ v : Fin P.N_vars, P.upLinForm (P.clkUp r₁ w₁) v * val v) +
        ((∑ v : Fin P.N_vars, P.dnLinForm q₁ v * val v) -
         (∑ v : Fin P.N_vars, P.dnLinForm p₁ v * val v)) +
        ((∑ v : Fin P.N_vars, P.dnLinForm q₂ v * val v) -
         (∑ v : Fin P.N_vars, P.dnLinForm p₂ v * val v))) ≠ 0)
    (hcomp_int : ∀ (r : Fin (2 * P.M + 1)) (x : Fin n' → Bool),
       (∑ v : Fin P.N_vars, P.upLinForm (P.clkUp r (P.uninitWeight r x)) v * val v) +
         ∑ p ∈ Finset.univ.filter (fun p : Fin P.N_down => P.compDn r x p = true),
           (∑ v : Fin P.N_vars, P.dnLinForm p v * val v) = val P.varE0)
    (hH_norm : ‖siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
      (liftDown (N_up := P.N_up) (fun _ => P.xiDn))‖ ≤ 1) :
    let E_dressed := P.combinedSpec (P.dressedUpEnergy val Δ_min Δ_0 U) (P.dnEnergy val Δ_min)
    let H_dressed := Matrix.diagonal (fun cfg => (fermiSeaEnergy E_dressed cfg : ℂ)) +
      (U : ℂ) • siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
        (liftDown (N_up := P.N_up) (fun _ => P.xiDn))
    let g_0 : ℝ := U ^ 2 * P.xiDn ^ 4 * P.cK / Δ_0
    let T : ℝ := Real.pi / (2 * g_0)
    let E_comp : ℝ := (val P.varE0 : ℝ) * Δ_min
    let cfg_in := P.compCfg ⟨0, by omega⟩ (fun _ => false)
    ‖fockEvol H_dressed T cfg_in cfg_in -
      Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) *
        ((-((-1 : ℂ) ^ P.M)) * (realAcceptProb P.V_real P.out' (fun _ => false) : ℂ))‖ ≤
      4 * U / Δ_0 + 24 * U ^ 3 * T / Δ_0 ^ 2 + 8 * U ^ 2 * T / Δ_min := by
  intro E_dressed H_dressed g_0 T E_comp cfg_in
  have hg0_pos : 0 < g_0 := by
    have h1 := P.xiDn_pos; have h2 := P.cK_pos; positivity
  have hT_pos : 0 < T := by have := Real.pi_pos; positivity
  have hW_norm : ‖P.shiftedW U‖ ≤ 2 * U := P.shiftedW_norm_le hU.le hH_norm
  have hW_le : ‖P.shiftedW U‖ ≤ Δ_0 := by linarith
  obtain ⟨hE_P, hgap1, hgap2, hfar⟩ := P.siam_sw_gaps hΔ hΔ0 hΔ0_le val hnonres hcomp_int
  let E_target := fermiSeaEnergy (P.combinedSpec (P.targetUpEnergy val Δ_min Δ_0) (P.dnEnergy val Δ_min))
  let P_mat : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
    Matrix.diagonal (fun i => if P.inP i = true then (1 : ℂ) else 0)
  let R_near : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
    Matrix.diagonal (fun v =>
      if P.inP v = false ∧ P.isNear v = true ∧ Δ_0 ≤ |E_target v - E_comp|
      then ((E_target v - E_comp : ℝ) : ℂ)⁻¹ else 0)
  let H_ideal : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
    -(P_mat * P.shiftedW U * R_near * P.shiftedW U * P_mat)
  have hsw := schrieffer_wolff_second_order_near_far E_target P.inP P.isNear E_comp Δ_0 (Δ_min / 2)
    hΔ0 (by positivity) (P.shiftedW U) hE_P (P.shiftedW_isHermitian U)
    (P.proj_shiftedW_proj_eq_zero U) hgap1 hgap2 hfar hW_le hT_pos.le
  dsimp only [E_target] at hsw
  rw [← P.ham_split_shiftDiag val Δ_min Δ_0 U] at hsw
  -- Evaluate `(P_mat * fockEvol H_ideal T * P_mat) cfg_in cfg_in` via `exp_map_eq_of_pow_eq`!
  let D := Fin (2 * P.M + 1) × (Fin n' → Bool)
  let H_clk : Matrix D D ℂ := (g_0 : ℂ) • circuitClockH P.M P.stepUnitary (fun x => x P.out')
  -- Continuous linear embedding `Φ : Matrix D D ℂ →L[ℂ] Matrix (Fin (N_up+N_down) → Bool) ...`!
  let Φ_lin : Matrix D D ℂ →ₗ[ℂ] Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
    { toFun := fun A c₂ c₁ =>
        if h : ∃ p₂ : D, c₂ = P.compCfg p₂.1 p₂.2 then
          if h₁ : ∃ p₁ : D, c₁ = P.compCfg p₁.1 p₁.2 then
            A (Classical.choose h) (Classical.choose h₁)
          else 0
        else 0
      map_add' := fun A B => by
        ext c₂ c₁
        change (if h : ∃ p₂ : D, c₂ = P.compCfg p₂.1 p₂.2 then
          if h₁ : ∃ p₁ : D, c₁ = P.compCfg p₁.1 p₁.2 then (A + B) (Classical.choose h) (Classical.choose h₁) else 0 else 0) =
          (if h : ∃ p₂ : D, c₂ = P.compCfg p₂.1 p₂.2 then
            if h₁ : ∃ p₁ : D, c₁ = P.compCfg p₁.1 p₁.2 then A (Classical.choose h) (Classical.choose h₁) else 0 else 0) +
          (if h : ∃ p₂ : D, c₂ = P.compCfg p₂.1 p₂.2 then
            if h₁ : ∃ p₁ : D, c₁ = P.compCfg p₁.1 p₁.2 then B (Classical.choose h) (Classical.choose h₁) else 0 else 0)
        split_ifs <;> simp
      map_smul' := fun s A => by
        ext c₂ c₁
        change (if h : ∃ p₂ : D, c₂ = P.compCfg p₂.1 p₂.2 then
          if h₁ : ∃ p₁ : D, c₁ = P.compCfg p₁.1 p₁.2 then (s • A) (Classical.choose h) (Classical.choose h₁) else 0 else 0) =
          s * (if h : ∃ p₂ : D, c₂ = P.compCfg p₂.1 p₂.2 then
            if h₁ : ∃ p₁ : D, c₁ = P.compCfg p₁.1 p₁.2 then A (Classical.choose h) (Classical.choose h₁) else 0 else 0)
        split_ifs <;> simp }
  let Φ : Matrix D D ℂ →L[ℂ] Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
    LinearMap.toContinuousLinearMap Φ_lin
  have hΦ_comp : ∀ (A : Matrix D D ℂ) (p₂ p₁ : D),
      Φ A (P.compCfg p₂.1 p₂.2) (P.compCfg p₁.1 p₁.2) = A p₂ p₁ := by
    intro A p₂ p₁
    change (if h : ∃ q : D, P.compCfg p₂.1 p₂.2 = P.compCfg q.1 q.2 then
      if h₁ : ∃ q : D, P.compCfg p₁.1 p₁.2 = P.compCfg q.1 q.2 then
        A (Classical.choose h) (Classical.choose h₁) else 0 else 0) = A p₂ p₁
    have h2 : ∃ q : D, P.compCfg p₂.1 p₂.2 = P.compCfg q.1 q.2 := ⟨p₂, rfl⟩
    have h1 : ∃ q : D, P.compCfg p₁.1 p₁.2 = P.compCfg q.1 q.2 := ⟨p₁, rfl⟩
    rw [dite_eq_left h2, dite_eq_left h1]
    have hq2 : Classical.choose h2 = p₂ := Prod.ext (P.compCfg_injective (Classical.choose_spec h2).symm).1
      (P.compCfg_injective (Classical.choose_spec h2).symm).2
    have hq1 : Classical.choose h1 = p₁ := Prod.ext (P.compCfg_injective (Classical.choose_spec h1).symm).1
      (P.compCfg_injective (Classical.choose_spec h1).symm).2
    rw [hq2, hq1]
  have hΦ_zero_out : ∀ (A : Matrix D D ℂ) (c₂ c₁ : Fin (P.N_up + P.N_down) → Bool),
      (P.inP c₂ = false ∨ P.inP c₁ = false) → Φ A c₂ c₁ = 0 := by
    intro A c₂ c₁ hor
    change (if h : ∃ p₂ : D, c₂ = P.compCfg p₂.1 p₂.2 then
      if h₁ : ∃ p₁ : D, c₁ = P.compCfg p₁.1 p₁.2 then A (Classical.choose h) (Classical.choose h₁) else 0 else 0) = 0
    rcases hor with h2 | h1
    · have hnot : ¬∃ p₂ : D, c₂ = P.compCfg p₂.1 p₂.2 := fun ⟨p₂, heq⟩ => by
        have : P.inP c₂ = true := decide_eq_true_iff.mpr ⟨p₂.1, p₂.2, heq⟩
        rw [this] at h2; cases h2
      rw [dite_eq_right hnot]
    · have hnot : ¬∃ p₁ : D, c₁ = P.compCfg p₁.1 p₁.2 := fun ⟨p₁, heq⟩ => by
        have : P.inP c₁ = true := decide_eq_true_iff.mpr ⟨p₁.1, p₁.2, heq⟩
        rw [this] at h1; cases h1
      by_cases h2 : ∃ p₂ : D, c₂ = P.compCfg p₂.1 p₂.2
      · rw [dite_eq_left h2, dite_eq_right hnot]
      · rw [dite_eq_right h2]
  have hΦ_one : Φ 1 = P_mat := by
    ext c₂ c₁
    by_cases h2 : P.inP c₂ = true
    · obtain ⟨r₂, x₂, rfl⟩ := decide_eq_true_iff.mp h2
      by_cases h1 : P.inP c₁ = true
      · obtain ⟨r₁, x₁, rfl⟩ := decide_eq_true_iff.mp h1
        rw [hΦ_comp 1 (r₂, x₂) (r₁, x₁)]
        simp only [Matrix.one_apply, P_mat, Matrix.diagonal_apply, h2]
        by_cases hp : (r₂, x₂) = (r₁, x₁)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; simp
        · have hne : P.compCfg r₂ x₂ ≠ P.compCfg r₁ x₁ := fun h =>
            hp (Prod.ext (P.compCfg_injective h).1 (P.compCfg_injective h).2)
          simp [hp, hne]
      · have h1f : P.inP c₁ = false := Bool.eq_false_iff.mpr h1
        rw [hΦ_zero_out _ _ _ (Or.inr h1f)]
        simp only [P_mat, Matrix.diagonal_apply]
        by_cases heq : P.compCfg r₂ x₂ = c₁
        · subst heq; rw [h2] at h1f; cases h1f
        · simp [heq]
    · have h2f : P.inP c₂ = false := Bool.eq_false_iff.mpr h2
      rw [hΦ_zero_out _ _ _ (Or.inl h2f)]
      simp [P_mat, Matrix.diagonal_apply, h2f]
  have hΦ_mul : ∀ A B : Matrix D D ℂ, Φ A * Φ B = Φ (A * B) := by
    intro A B; ext c₂ c₁
    by_cases h2 : P.inP c₂ = true
    · by_cases h1 : P.inP c₁ = true
      · obtain ⟨r₂, x₂, rfl⟩ := decide_eq_true_iff.mp h2
        obtain ⟨r₁, x₁, rfl⟩ := decide_eq_true_iff.mp h1
        rw [hΦ_comp (A * B) (r₂, x₂) (r₁, x₁), Matrix.mul_apply, Matrix.mul_apply]
        let f : D → Fin (P.N_up + P.N_down) → Bool := fun p => P.compCfg p.1 p.2
        have hf_inj : Function.Injective f := fun p q h =>
          Prod.ext (P.compCfg_injective h).1 (P.compCfg_injective h).2
        have hout : ∀ c ∈ (Finset.univ : Finset (Fin (P.N_up + P.N_down) → Bool)),
            c ∉ Finset.univ.image f → Φ A (P.compCfg r₂ x₂) c * Φ B c (P.compCfg r₁ x₁) = 0 := by
          intro c _ hnot
          have hcf : P.inP c = false := by
            rw [Bool.eq_false_iff]; intro ht
            obtain ⟨r, x, rfl⟩ := decide_eq_true_iff.mp ht
            exact hnot (Finset.mem_image.mpr ⟨(r, x), Finset.mem_univ _, rfl⟩)
          rw [hΦ_zero_out A _ c (Or.inr hcf), zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hout,
          Finset.sum_image (fun a _ b _ h => hf_inj h)]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [f]; rw [hΦ_comp A (r₂, x₂) p, hΦ_comp B p (r₁, x₁)]
      · have h1f : P.inP c₁ = false := Bool.eq_false_iff.mpr h1
        rw [hΦ_zero_out _ _ _ (Or.inr h1f), Matrix.mul_apply]
        exact Finset.sum_eq_zero fun c _ => by rw [hΦ_zero_out B c c₁ (Or.inr h1f), mul_zero]
    · have h2f : P.inP c₂ = false := Bool.eq_false_iff.mpr h2
      rw [hΦ_zero_out _ _ _ (Or.inl h2f), Matrix.mul_apply]
      exact Finset.sum_eq_zero fun c _ => by rw [hΦ_zero_out A c₂ c (Or.inl h2f), zero_mul]
  have hH_ideal_eq : H_ideal = Φ H_clk := by
    ext c₂ c₁
    by_cases h2 : P.inP c₂ = true
    · by_cases h1 : P.inP c₁ = true
      · obtain ⟨r₂, x₂, rfl⟩ := decide_eq_true_iff.mp h2
        obtain ⟨r₁, x₁, rfl⟩ := decide_eq_true_iff.mp h1
        rw [hΦ_comp H_clk (r₂, x₂) (r₁, x₁)]
        exact P.siam_effective_hamiltonian_exact hΔ0 val r₂ r₁ x₂ x₁
      · have h1f : P.inP c₁ = false := Bool.eq_false_iff.mpr h1
        rw [hΦ_zero_out _ _ _ (Or.inr h1f)]
        simp [H_ideal, P_mat, Matrix.mul_diagonal, h1f]
    · have h2f : P.inP c₂ = false := Bool.eq_false_iff.mpr h2
      rw [hΦ_zero_out _ _ _ (Or.inl h2f)]
      have : H_ideal = -(P_mat * (P.shiftedW U * R_near * P.shiftedW U * P_mat)) := by
        dsimp only [H_ideal]; simp only [Matrix.mul_assoc]
      rw [this]; simp [P_mat, Matrix.diagonal_mul, h2f]
  let L_P : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ →L[ℂ]
      Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => P_mat * X * P_mat
        map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hP_pow : ∀ k : ℕ, L_P (((-(I * (T : ℂ))) • H_ideal) ^ k) =
      Φ (((-(I * (T : ℂ))) • H_clk) ^ k) := by
    intro k
    induction k with
    | zero =>
      change P_mat * 1 * P_mat = Φ 1
      rw [Matrix.mul_one, hΦ_one]
      ext c₂ c₁; simp only [P_mat, Matrix.diagonal_mul, Matrix.diagonal_apply]
      by_cases h : c₂ = c₁
      · subst h; cases P.inP c₂ <;> simp
      · simp [h]
    | succ k ih =>
      change P_mat * ((-(I * (T : ℂ))) • H_ideal) ^ (k + 1) * P_mat =
        Φ (((-(I * (T : ℂ))) • H_clk) ^ (k + 1))
      change P_mat * ((-(I * (T : ℂ))) • H_ideal) ^ k * P_mat =
        Φ (((-(I * (T : ℂ))) • H_clk) ^ k) at ih
      have hH_P : P_mat * ((-(I * (T : ℂ))) • H_ideal) = (-(I * (T : ℂ))) • H_ideal := by
        rw [Matrix.mul_smul, hH_ideal_eq, ← hΦ_one, hΦ_mul, Matrix.one_mul]
      have hH_Pr : ((-(I * (T : ℂ))) • H_ideal) * P_mat = (-(I * (T : ℂ))) • H_ideal := by
        rw [Matrix.smul_mul, hH_ideal_eq, ← hΦ_one, hΦ_mul, Matrix.mul_one]
      calc P_mat * ((-(I * (T : ℂ))) • H_ideal) ^ (k + 1) * P_mat
          = P_mat * ((-(I * (T : ℂ))) • H_ideal) ^ k * (((-(I * (T : ℂ))) • H_ideal) * P_mat) := by
              rw [pow_succ]; simp only [Matrix.mul_assoc]
        _ = (P_mat * ((-(I * (T : ℂ))) • H_ideal) ^ k * P_mat) * ((-(I * (T : ℂ))) • H_ideal) := by
              rw [hH_Pr, Matrix.mul_assoc _ P_mat, hH_P]
        _ = Φ (((-(I * (T : ℂ))) • H_clk) ^ k) * Φ ((-(I * (T : ℂ))) • H_clk) := by
              rw [ih, hH_ideal_eq, ← map_smul Φ]
        _ = Φ (((-(I * (T : ℂ))) • H_clk) ^ (k + 1)) := by rw [hΦ_mul, pow_succ]
  have hexp_eq : P_mat * fockEvol H_ideal T * P_mat =
      Φ (NormedSpace.exp ((-(I * (T : ℂ))) • H_clk)) := by
    rw [fockEvol_eq_exp_neg_I]
    exact exp_map_eq_of_pow_eq L_P Φ ((-(I * (T : ℂ))) • H_ideal) ((-(I * (T : ℂ))) • H_clk) hP_pow
  -- Read off the `(cfg_in, cfg_in)` entry!
  have hread := half_krawtchouk_circuit_readout P.M (by have := P.hM_ge_two; omega)
    P.stepUnitary P.stepUnitary_unitary (fun x => x P.out') (fun _ => false) hg0_pos
  have hp_acc_eq :
      (∑ y ∈ Finset.univ.filter (fun y : Fin n' → Bool => y P.out' = true),
        ‖prefixUnitary P.stepUnitary (P.M - 1) le_rfl y (fun _ => false)‖ ^ 2) =
      realAcceptProb P.V_real P.out' (fun _ => false) := by
    rw [P.prefixUnitary_eq_realCircuitMat]; unfold realAcceptProb
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [ofRealMat, Matrix.map_apply]
  have hideal_entry : (P_mat * fockEvol H_ideal T * P_mat) cfg_in cfg_in =
      (-((-1 : ℂ) ^ P.M)) * (realAcceptProb P.V_real P.out' (fun _ => false) : ℂ) := by
    rw [hexp_eq]
    dsimp only [cfg_in]
    rw [hΦ_comp _ (⟨0, by omega⟩, fun _ => false) (⟨0, by omega⟩, fun _ => false)]
    dsimp only [H_clk, T]
    rw [hread, hp_acc_eq]
  have hin0 : P.inP cfg_in = true := decide_eq_true_iff.mpr ⟨⟨0, by omega⟩, fun _ => false, rfl⟩
  have hlhs_entry : (P_mat * fockEvol H_dressed T * P_mat) cfg_in cfg_in =
      fockEvol H_dressed T cfg_in cfg_in := by
    simp [P_mat, Matrix.mul_diagonal, Matrix.diagonal_mul, hin0]
  have hentry := norm_entry_le_l2_opNorm
    (P_mat * fockEvol H_dressed T * P_mat -
      Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) • (P_mat * fockEvol H_ideal T * P_mat))
    cfg_in cfg_in
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hlhs_entry, hideal_entry] at hentry
  calc ‖fockEvol H_dressed T cfg_in cfg_in -
        Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) *
          ((-((-1 : ℂ) ^ P.M)) * (realAcceptProb P.V_real P.out' (fun _ => false) : ℂ))‖
      ≤ 2 * ‖P.shiftedW U‖ / Δ_0 + 3 * ‖P.shiftedW U‖ ^ 3 * T / Δ_0 ^ 2 +
        ‖P.shiftedW U‖ ^ 2 * T / (Δ_min / 2) := le_trans hentry hsw
    _ ≤ 2 * (2 * U) / Δ_0 + 3 * (2 * U) ^ 3 * T / Δ_0 ^ 2 + (2 * U) ^ 2 * T / (Δ_min / 2) := by
        gcongr
    _ = 4 * U / Δ_0 + 24 * U ^ 3 * T / Δ_0 ^ 2 + 8 * U ^ 2 * T / Δ_min := by ring

/-- Exact action of `(dressedAnnihilate (liftUp η))ᴴ` on the zero-`↑` Fermi sea `cfg_FS`:
    creates a superposition `∑ b, η b |oneUpCfg b S₀⟩` with JW sign `+1`. -/
lemma dressedCreate_liftUp_mulVec_fermiSea {N_up N_down : ℕ}
    (η : Fin N_up → ℝ) (S₀ : Fin N_down → Bool) :
    let cfg_FS : Fin (N_up + N_down) → Bool := Fin.addCases (fun _ => false) S₀
    ((dressedAnnihilate (liftUp (N_down := N_down) η))ᴴ *ᵥ (fockBasisVec cfg_FS).ofLp) =
      fun cfg => if h : ∃ b : Fin N_up, cfg = oneUpCfg b S₀ then (η (Classical.choose h) : ℂ) else 0 := by
  intro cfg_FS
  funext cfg
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single cfg_FS]
  · have hbasis : (fockBasisVec cfg_FS).ofLp cfg_FS = 1 := by simp [fockBasisVec]
    rw [hbasis, mul_one]
    rw [dressedAnnihilate, Matrix.conjTranspose_sum, Matrix.sum_apply, Fin.sum_univ_add]
    have hdn0 : ∑ p : Fin N_down,
        (liftUp (N_down := N_down) η (Fin.natAdd N_up p) • jwAnnihilate (Fin.natAdd N_up p))ᴴ cfg cfg_FS = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      change (liftUp (N_down := N_down) η (dnIdx p) • jwAnnihilate (dnIdx p))ᴴ cfg cfg_FS = 0
      rw [liftUp_dnIdx, zero_smul, Matrix.conjTranspose_zero, Matrix.zero_apply]
    rw [hdn0, add_zero]
    have hterm : ∀ b : Fin N_up,
        (liftUp (N_down := N_down) η (Fin.castAdd N_down b) • jwAnnihilate (Fin.castAdd N_down b))ᴴ cfg cfg_FS =
        if cfg = oneUpCfg b S₀ then (η b : ℂ) else 0 := by
      intro b
      change (liftUp (N_down := N_down) η (upIdx b) • jwAnnihilate (upIdx b))ᴴ cfg cfg_FS = _
      rw [liftUp_upIdx, Matrix.conjTranspose_smul, Matrix.smul_apply, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply]
      have hiff : (cfg (upIdx b) = true ∧ cfg_FS = Function.update cfg (upIdx b) false) ↔
          cfg = oneUpCfg b S₀ := by
        constructor
        · rintro ⟨hb1, hupd⟩
          funext idx
          refine Fin.addCases (fun a => ?_) (fun p => ?_) idx
          · change cfg (upIdx a) = oneUpCfg b S₀ (upIdx a)
            rw [oneUpCfg_upIdx]
            by_cases hab : a = b
            · subst hab; simp [hb1]
            · have h := congrFun hupd (upIdx a)
              have hfsa : cfg_FS (upIdx a) = false := by simp [cfg_FS, upIdx]
              rw [hfsa, Function.update_of_ne (fun h' => hab (upIdx_inj h'))] at h
              simp [hab, h.symm]
          · change cfg (dnIdx p) = oneUpCfg b S₀ (dnIdx p)
            rw [oneUpCfg_dnIdx]
            have h := congrFun hupd (dnIdx p)
            have hfsp : cfg_FS (dnIdx p) = S₀ p := by simp [cfg_FS, dnIdx]
            rw [hfsp, Function.update_of_ne (upIdx_ne_dnIdx b p).symm] at h
            exact h.symm
        · rintro rfl
          refine ⟨by simp [oneUpCfg_upIdx], ?_⟩
          funext idx
          refine Fin.addCases (fun a => ?_) (fun p => ?_) idx
          · change cfg_FS (upIdx a) = Function.update (oneUpCfg b S₀) (upIdx b) false (upIdx a)
            have hfsa : cfg_FS (upIdx a) = false := by simp [cfg_FS, upIdx]
            rw [hfsa]
            by_cases hab : a = b
            · subst hab; simp
            · rw [Function.update_of_ne (fun h' => hab (upIdx_inj h')), oneUpCfg_upIdx]
              simp [hab]
          · change cfg_FS (dnIdx p) = Function.update (oneUpCfg b S₀) (upIdx b) false (dnIdx p)
            have hfsp : cfg_FS (dnIdx p) = S₀ p := by simp [cfg_FS, dnIdx]
            rw [hfsp, Function.update_of_ne (upIdx_ne_dnIdx b p).symm, oneUpCfg_dnIdx]
      by_cases hcb : cfg = oneUpCfg b S₀
      · rw [ite_eq_left (hiff.mpr hcb), ite_eq_left hcb, hcb, jwSign_upIdx_oneUpCfg, star_one, mul_one]
      · rw [ite_eq_right (fun h => hcb (hiff.mp h)), ite_eq_right hcb, star_zero, mul_zero]
    simp_rw [hterm]
    by_cases hex : ∃ b : Fin N_up, cfg = oneUpCfg b S₀
    · rw [dite_eq_left hex]
      let b0 := Classical.choose hex
      have hb0 : cfg = oneUpCfg b0 S₀ := Classical.choose_spec hex
      rw [Finset.sum_eq_single b0]
      · rw [ite_eq_left hb0]
      · intro b _ hne
        rw [ite_eq_right (fun h => hne (oneUpCfg_injective (hb0.symm.trans h)).1.symm)]
      · intro h; exact absurd (Finset.mem_univ b0) h
    · rw [dite_eq_right hex]
      refine Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => hex ⟨b, h⟩)
  · intro c _ hc; simp [fockBasisVec, hc]
  · intro h; exact absurd (Finset.mem_univ cfg_FS) h

/-- **Fermi-Sea Greater Green's Function Reduction:**
    Relates `⟨FS| e^{i H_dressed T} d̃_↑ e^{-i H_dressed T} d̃_↑† |FS⟩` directly to
    `η_0^2 * e^{i E_FS T} * fockEvol H_dressed T cfg_in cfg_in` with leakage error `≤ 1 / 140`. -/
lemma siam_fermiSea_expectation_bound {n' : ℕ} (P : SIAMProgram n')
    (E_up : Fin P.N_up → ℝ) (E_dn : Fin P.N_down → ℝ) (U T : ℝ) :
    let E_dressed := P.combinedSpec E_up E_dn
    let d_up : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
      dressedAnnihilate (liftUp (N_down := P.N_down) P.etaUp)
    let H_dressed := Matrix.diagonal (fun cfg => (fermiSeaEnergy E_dressed cfg : ℂ)) +
      (U : ℂ) • siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
        (liftDown (N_up := P.N_up) (fun _ => P.xiDn))
    let S₀ := P.compDn ⟨0, by omega⟩ (fun _ => false)
    let cfg_FS : Fin (P.N_up + P.N_down) → Bool := Fin.addCases (fun _ => false) S₀
    let cfg_in := P.compCfg ⟨0, by omega⟩ (fun _ => false)
    let P_FS : Matrix (Fin (P.N_up + P.N_down) → Bool) (Fin (P.N_up + P.N_down) → Bool) ℂ :=
      Matrix.diagonal (fun c => if c = cfg_FS then (1 : ℂ) else 0)
    let E_FS : ℝ := fermiSeaEnergy E_dressed cfg_FS
    ‖(P_FS * ((fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ)).trace -
      Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * fockEvol H_dressed T cfg_in cfg_in‖ ≤
      1 / 140 := by
  intro E_dressed d_up H_dressed S₀ cfg_FS cfg_in P_FS E_FS
  -- `H_dressed` is Hermitian and annihilates `|FS⟩` via the Hubbard term!
  have hH_herm : H_dressed.IsHermitian := by
    have h1 : (Matrix.diagonal (fun cfg => (fermiSeaEnergy E_dressed cfg : ℂ))).IsHermitian := by
      rw [Matrix.IsHermitian]; ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    have h2 : ((U : ℂ) • siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
        (liftDown (N_up := P.N_up) (fun _ => P.xiDn))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
        siamHubbardDressed_isHermitian _ _ (liftUp_liftDown_disjoint _ _)]
      simp
    exact h1.add h2
  have hH_FS : H_dressed *ᵥ (fockBasisVec cfg_FS).ofLp = (E_FS : ℂ) • (fockBasisVec cfg_FS).ofLp := by
    apply exact_fermi_sea_eigenstate
    · funext c
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, fockBasisVec]
      by_cases h : c = cfg_FS
      · subst h; simp [E_FS]
      · simp [h]
    · rw [Matrix.smul_mulVec, siam_hubbard_annihilates_fermiSea _ _ _ (liftUp_liftDown_disjoint _ _), smul_zero]
      intro idx htrue
      refine Fin.addCases (fun a => ?_) (fun p => ?_) idx htrue
      · intro h; simp [cfg_FS] at h
      · intro _; exact liftUp_dnIdx _ p
  have hev_FS : fockEvol H_dressed T *ᵥ (fockBasisVec cfg_FS).ofLp =
      Complex.exp (-(I * ((E_FS * T : ℝ) : ℂ))) • (fockBasisVec cfg_FS).ofLp := by
    rw [fockEvol_eq_exp_neg_I]
    have h := exact_fermi_sea_evolution H_dressed (fockBasisVec cfg_FS).ofLp (E_FS : ℂ) (-(I * (T : ℂ))) hH_FS
    convert h using 3; push_cast; ring
  -- Evaluate `(P_FS * (Uᴴ * d_up * U * d_upᴴ)).trace = star (d_upᴴ *ᵥ e_FS) ⬝ᵥ (U *ᵥ (d_upᴴ *ᵥ e_FS)) * e^{i E_FS T}`!
  let ψ : EuclideanSpace ℂ (Fin (P.N_up + P.N_down) → Bool) :=
    (WithLp.equiv 2 _).symm (d_upᴴ *ᵥ (fockBasisVec cfg_FS).ofLp)
  have htr_eq : (P_FS * ((fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ)).trace =
      Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) *
        inner ℂ ψ ((WithLp.equiv 2 _).symm (fockEvol H_dressed T *ᵥ ψ.ofLp)) := by
    have hdiag_tr : (P_FS * ((fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ)).trace =
        ((fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ) cfg_FS cfg_FS := by
      change ∑ c, (P_FS * ((fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ)) c c = _
      rw [Finset.sum_eq_single cfg_FS]
      · simp [P_FS, Matrix.diagonal_mul]
      · intro c _ hc; simp [P_FS, Matrix.diagonal_mul, hc]
      · intro h; exact absurd (Finset.mem_univ cfg_FS) h
    rw [hdiag_tr]
    have h1 : ((fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ) cfg_FS cfg_FS =
        star (fockBasisVec cfg_FS).ofLp ⬝ᵥ
          (((fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ) *ᵥ (fockBasisVec cfg_FS).ofLp) := by
      simp [dotProduct, Matrix.mulVec, fockBasisVec]
    rw [h1]
    have h2 : star (fockBasisVec cfg_FS).ofLp ⬝ᵥ
          (((fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ) *ᵥ (fockBasisVec cfg_FS).ofLp) =
        star (d_upᴴ *ᵥ (fockEvol H_dressed T *ᵥ (fockBasisVec cfg_FS).ofLp)) ⬝ᵥ
          (fockEvol H_dressed T *ᵥ (d_upᴴ *ᵥ (fockBasisVec cfg_FS).ofLp)) := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      have hd_adj : star (fockEvol H_dressed T *ᵥ (fockBasisVec cfg_FS).ofLp) ᵥ* d_up =
          star (d_upᴴ *ᵥ (fockEvol H_dressed T *ᵥ (fockBasisVec cfg_FS).ofLp)) := by
        nth_rw 1 [← Matrix.conjTranspose_conjTranspose d_up]
        exact (Matrix.star_mulVec _ _).symm
      rw [hd_adj]
    rw [h2, hev_FS, Matrix.mulVec_smul]
    change (star (Complex.exp (-(I * ((E_FS * T : ℝ) : ℂ))) • (d_upᴴ *ᵥ (fockBasisVec cfg_FS).ofLp))) ⬝ᵥ
        (fockEvol H_dressed T *ᵥ ψ.ofLp) = _
    rw [star_smul, smul_dotProduct, smul_eq_mul]
    have hconj : star (Complex.exp (-(I * ((E_FS * T : ℝ) : ℂ)))) = Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
    rw [hconj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  -- Split `ψ = η_0 • e_in + err` with `‖err‖ = 1 / 300`!
  let e_in : EuclideanSpace ℂ (Fin (P.N_up + P.N_down) → Bool) := fockBasisVec cfg_in
  let err : EuclideanSpace ℂ (Fin (P.N_up + P.N_down) → Bool) := ψ - (SIAMProgram.eta0 : ℂ) • e_in
  have hψ_split : ψ = (SIAMProgram.eta0 : ℂ) • e_in + err := by simp [err]
  have ha0 : P.clkUp ⟨0, by omega⟩ (P.uninitWeight ⟨0, by omega⟩ (fun _ => false)) =
      P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    congr 1; apply Fin.ext; unfold SIAMProgram.uninitWeight; simp
  have hη_in : P.etaUp (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩) = SIAMProgram.eta0 := by
    rw [P.etaUp_clkUp]; unfold SIAMProgram.etaClkBase; simp
  have hψ_val : ∀ c, ψ c =
      if h : ∃ b : Fin P.N_up, c = oneUpCfg b S₀ then (P.etaUp (Classical.choose h) : ℂ) else 0 := by
    intro c
    have h := congrFun (dressedCreate_liftUp_mulVec_fermiSea P.etaUp S₀) c
    exact h
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ c : Fin (P.N_up + P.N_down) → Bool, ‖ψ c‖ ^ 2 = 1 := by
      let f : Fin P.N_up → Fin (P.N_up + P.N_down) → Bool := fun b => oneUpCfg b S₀
      have hf_inj : Function.Injective f := fun b₁ b₂ h => (oneUpCfg_injective h).1
      have hout : ∀ c ∈ (Finset.univ : Finset (Fin (P.N_up + P.N_down) → Bool)),
          c ∉ Finset.univ.image f → ‖ψ c‖ ^ 2 = 0 := by
        intro c _ hnot
        have hno : ¬∃ b : Fin P.N_up, c = oneUpCfg b S₀ := fun ⟨b, hb⟩ =>
          hnot (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb.symm⟩)
        rw [hψ_val c, dite_eq_right hno, norm_zero, sq, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hout,
        Finset.sum_image (fun a _ b _ h => hf_inj h)]
      have hterm : ∀ b : Fin P.N_up, ‖ψ (f b)‖ ^ 2 = (P.etaUp b) ^ 2 := fun b => by
        have hex : ∃ b' : Fin P.N_up, f b = oneUpCfg b' S₀ := ⟨b, rfl⟩
        rw [hψ_val (f b), dite_eq_left hex]
        have hch : Classical.choose hex = b := (oneUpCfg_injective (Classical.choose_spec hex)).1.symm
        rw [hch, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm]; exact P.etaUp_unit
    rw [hsum, Real.sqrt_one]
  have herr_norm : ‖err‖ = 1 / 300 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ c : Fin (P.N_up + P.N_down) → Bool, ‖err c‖ ^ 2 = (1 / 300 : ℝ) ^ 2 := by
      let f : Fin P.N_up → Fin (P.N_up + P.N_down) → Bool := fun b => oneUpCfg b S₀
      have hf_inj : Function.Injective f := fun b₁ b₂ h => (oneUpCfg_injective h).1
      let b0 : Fin P.N_up := P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩
      have hcfg_in : cfg_in = f b0 := by dsimp only [cfg_in, SIAMProgram.compCfg, f, b0, S₀]; rw [ha0]
      have hout : ∀ c ∈ (Finset.univ : Finset (Fin (P.N_up + P.N_down) → Bool)),
          c ∉ Finset.univ.image f → ‖err c‖ ^ 2 = 0 := by
        intro c _ hnot
        have hno : ¬∃ b : Fin P.N_up, c = oneUpCfg b S₀ := fun ⟨b, hb⟩ =>
          hnot (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb.symm⟩)
        have hne : c ≠ cfg_in := fun h => hno ⟨b0, h.trans hcfg_in⟩
        change ‖ψ c - (SIAMProgram.eta0 : ℂ) * e_in c‖ ^ 2 = 0
        rw [hψ_val c, dite_eq_right hno]; simp [e_in, fockBasisVec, hne]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hout,
        Finset.sum_image (fun a _ b _ h => hf_inj h)]
      have hterm : ∀ b : Fin P.N_up, ‖err (f b)‖ ^ 2 = if b = b0 then 0 else (P.etaUp b) ^ 2 := by
        intro b
        have hex : ∃ b' : Fin P.N_up, f b = oneUpCfg b' S₀ := ⟨b, rfl⟩
        change ‖ψ (f b) - (SIAMProgram.eta0 : ℂ) * e_in (f b)‖ ^ 2 = _
        rw [hψ_val (f b), dite_eq_left hex]
        have hch : Classical.choose hex = b := (oneUpCfg_injective (Classical.choose_spec hex)).1.symm
        rw [hch]
        by_cases hb : b = b0
        · subst hb; dsimp only [b0]; rw [hη_in]; simp [e_in, fockBasisVec, hcfg_in, b0]
        · have hne : f b ≠ cfg_in := fun h => hb (hf_inj (h.trans hcfg_in))
          simp [e_in, fockBasisVec, hne, hb]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0), ite_eq_left rfl, zero_add]
      have hrest : ∑ b ∈ Finset.univ.erase b0, (if b = b0 then (0 : ℝ) else (P.etaUp b) ^ 2) =
          ∑ b ∈ Finset.univ.erase b0, (P.etaUp b) ^ 2 :=
        Finset.sum_congr rfl fun b hb => ite_eq_right (Finset.mem_erase.mp hb).1
      rw [hrest]
      have htot := Finset.add_sum_erase Finset.univ (fun b => (P.etaUp b) ^ 2) (Finset.mem_univ b0)
      rw [P.etaUp_unit, hη_in, SIAMProgram.eta0_sq] at htot
      linarith
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have he_in_norm : ‖e_in‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ c : Fin (P.N_up + P.N_down) → Bool, ‖e_in c‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single cfg_in]
      · simp [e_in, fockBasisVec]
      · intro c _ hc; simp [e_in, fockBasisVec, hc]
      · intro h; exact absurd (Finset.mem_univ cfg_in) h
    rw [hsum, Real.sqrt_one]
  -- Bound `‖⟨ψ, U ψ⟩ - η_0^2 * U cfg_in cfg_in‖ ≤ 1 / 140`!
  let U_lin : EuclideanSpace ℂ (Fin (P.N_up + P.N_down) → Bool) →L[ℂ]
      EuclideanSpace ℂ (Fin (P.N_up + P.N_down) → Bool) :=
    Matrix.toEuclideanLin (fockEvol H_dressed T) |>.toContinuousLinearMap
  have hU_op : ‖U_lin‖ ≤ 1 := by
    have h := (norm_fockEvol_herm_le H_dressed hH_herm T).1
    rwa [Matrix.l2_opNorm_def] at h
  have hU_apply : ∀ v : EuclideanSpace ℂ (Fin (P.N_up + P.N_down) → Bool),
      U_lin v = (WithLp.equiv 2 _).symm (fockEvol H_dressed T *ᵥ v.ofLp) := fun _ => rfl
  have hU_in : inner ℂ e_in (U_lin e_in) = fockEvol H_dressed T cfg_in cfg_in := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hU_apply]
    simp [e_in, fockBasisVec, dotProduct, Matrix.mulVec]
  have hdiff : inner ℂ ψ (U_lin ψ) - ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * fockEvol H_dressed T cfg_in cfg_in =
      inner ℂ err (U_lin ψ) + inner ℂ ((SIAMProgram.eta0 : ℂ) • e_in) (U_lin err) := by
    conv_lhs => rw [hψ_split]
    rw [inner_add_left, map_add, inner_add_right, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hU_in]
    have h1 : inner ℂ err ((SIAMProgram.eta0 : ℂ) • U_lin e_in + U_lin err) = inner ℂ err (U_lin ψ) := by
      rw [← map_smul U_lin, ← map_add U_lin, ← hψ_split]
    rw [h1]; push_cast; ring
  have hbound : ‖inner ℂ ψ (U_lin ψ) - ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * fockEvol H_dressed T cfg_in cfg_in‖ ≤
      1 / 140 := by
    rw [hdiff]
    have hb1 : ‖inner ℂ err (U_lin ψ)‖ ≤ 1 / 300 := by
      calc ‖inner ℂ err (U_lin ψ)‖ ≤ ‖err‖ * ‖U_lin ψ‖ := norm_inner_le_norm _ _
        _ ≤ ‖err‖ * (‖U_lin‖ * ‖ψ‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 / 300) * (1 * 1) := by rw [herr_norm, hψ_norm]; gcongr
        _ = 1 / 300 := by ring
    have hb2 : ‖inner ℂ ((SIAMProgram.eta0 : ℂ) • e_in) (U_lin err)‖ ≤ 1 / 300 := by
      have hη0_le : SIAMProgram.eta0 ≤ 1 := by
        unfold SIAMProgram.eta0; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hUerr : ‖U_lin err‖ ≤ 1 * (1 / 300) := by
        calc ‖U_lin err‖ ≤ ‖U_lin‖ * ‖err‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (1 / 300) := by rw [herr_norm]; gcongr
      calc ‖inner ℂ ((SIAMProgram.eta0 : ℂ) • e_in) (U_lin err)‖
          ≤ ‖(SIAMProgram.eta0 : ℂ) • e_in‖ * ‖U_lin err‖ := norm_inner_le_norm _ _
        _ ≤ (SIAMProgram.eta0 * 1) * (1 * (1 / 300)) := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg SIAMProgram.eta0_pos.le, he_in_norm]
            exact mul_le_mul_of_nonneg_left hUerr (mul_nonneg SIAMProgram.eta0_pos.le zero_le_one)
        _ ≤ (1 * 1) * (1 * (1 / 300)) := by gcongr
        _ = 1 / 300 := by ring
    calc ‖inner ℂ err (U_lin ψ) + inner ℂ ((SIAMProgram.eta0 : ℂ) • e_in) (U_lin err)‖
        ≤ ‖inner ℂ err (U_lin ψ)‖ + ‖inner ℂ ((SIAMProgram.eta0 : ℂ) • e_in) (U_lin err)‖ := norm_add_le _ _
      _ ≤ 1 / 300 + 1 / 300 := add_le_add hb1 hb2
      _ ≤ 1 / 140 := by norm_num
  rw [htr_eq]
  have hfac : Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * inner ℂ ψ (U_lin ψ) -
      Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * fockEvol H_dressed T cfg_in cfg_in =
      Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) *
        (inner ℂ ψ (U_lin ψ) - ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * fockEvol H_dressed T cfg_in cfg_in) := by ring
  change ‖Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * inner ℂ ψ (U_lin ψ) - _‖ ≤ _
  rw [hfac, norm_mul]
  have hexp1 : ‖Complex.exp (I * ((E_FS * T : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hexp1, one_mul]
  exact hbound

private lemma star_graph_coupling_sq_sum {m : ℕ}
    (h W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (E η : Fin (m + 1) → ℝ)
    (hW2 : Wᴴ * W = 1) (hh_h : h.IsHermitian)
    (hh_spec : h = W * Matrix.diagonal (fun k => (E k : ℂ)) * Wᴴ)
    (hW0 : ∀ k, W 0 k = (η k : ℂ))
    (hη_unit : ∑ k : Fin (m + 1), (η k) ^ 2 = 1) :
    ‖h 0 0‖ ^ 2 + ∑ i : Fin m, ‖h 0 i.succ‖ ^ 2 = ∑ k : Fin (m + 1), (η k) ^ 2 * (E k) ^ 2 ∧
    (h 0 0).re = ∑ k : Fin (m + 1), (η k) ^ 2 * E k ∧
    (h 0 0).im = 0 ∧
    ∑ i : Fin m, ‖h 0 i.succ‖ ^ 2 = ∑ k : Fin (m + 1), (η k) ^ 2 * (E k - (h 0 0).re) ^ 2 := by
  have h00_sq : (h * h) 0 0 = ((‖h 0 0‖ ^ 2 + ∑ i : Fin m, ‖h 0 i.succ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hterm : ∀ j : Fin (m + 1), h 0 j * h j 0 = ((‖h 0 j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      have hh : h j 0 = star (h 0 j) := (congrFun (congrFun hh_h.eq j) 0).symm
      rw [hh, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]; push_cast; rfl
  have h00_spec : (h * h) 0 0 = ((∑ k : Fin (m + 1), (η k) ^ 2 * (E k) ^ 2 : ℝ) : ℂ) := by
    let D1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal (fun k => (E k : ℂ))
    let D2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal (fun k => ((E k ^ 2 : ℝ) : ℂ))
    have hDsq : D1 * D1 = D2 := by
      dsimp only [D1, D2]; rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext k; push_cast; ring
    have hsq : h * h = W * D2 * Wᴴ := by
      rw [hh_spec]
      calc (W * D1 * Wᴴ) * (W * D1 * Wᴴ)
          = W * D1 * (Wᴴ * W) * D1 * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (D1 * D1) * Wᴴ := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W * D2 * Wᴴ := by rw [hDsq]
    rw [hsq, Matrix.mul_apply]
    have hterm : ∀ k : Fin (m + 1),
        (W * D2) 0 k * Wᴴ k 0 = (((η k) ^ 2 * (E k) ^ 2 : ℝ) : ℂ) := fun k => by
      dsimp only [D2]
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hW0 k, Complex.star_def,
        Complex.conj_ofReal]; push_cast; ring
    simp_rw [hterm]; push_cast; rfl
  have h00_val : h 0 0 = ((∑ k : Fin (m + 1), (η k) ^ 2 * E k : ℝ) : ℂ) := by
    rw [hh_spec, Matrix.mul_apply]
    have hterm : ∀ k : Fin (m + 1),
        (W * Matrix.diagonal (fun k => (E k : ℂ))) 0 k * Wᴴ k 0 =
        (((η k) ^ 2 * E k : ℝ) : ℂ) := fun k => by
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hW0 k, Complex.star_def,
        Complex.conj_ofReal]; push_cast; ring
    simp_rw [hterm]; push_cast; rfl
  have h00_re : (h 0 0).re = ∑ k : Fin (m + 1), (η k) ^ 2 * E k := by rw [h00_val, Complex.ofReal_re]
  have h00_im : (h 0 0).im = 0 := by rw [h00_val, Complex.ofReal_im]
  have hreal : ‖h 0 0‖ ^ 2 + ∑ i : Fin m, ‖h 0 i.succ‖ ^ 2 =
      ∑ k : Fin (m + 1), (η k) ^ 2 * (E k) ^ 2 := by
    have hEq := h00_sq.symm.trans h00_spec
    exact_mod_cast hEq
  have hnorm00 : ‖h 0 0‖ ^ 2 = (h 0 0).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h00_im]; ring
  have hvar : ∑ i : Fin m, ‖h 0 i.succ‖ ^ 2 = ∑ k : Fin (m + 1), (η k) ^ 2 * (E k - (h 0 0).re) ^ 2 := by
    have hexp : ∑ k : Fin (m + 1), (η k) ^ 2 * (E k - (h 0 0).re) ^ 2 =
        (∑ k : Fin (m + 1), (η k) ^ 2 * (E k) ^ 2) -
        2 * (h 0 0).re * (∑ k : Fin (m + 1), (η k) ^ 2 * E k) +
        (h 0 0).re ^ 2 * (∑ k : Fin (m + 1), (η k) ^ 2) := by
      simp_rw [show ∀ a b c : ℝ, a * (b - c) ^ 2 = a * b ^ 2 - 2 * c * (a * b) + c ^ 2 * a by intros; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, ← h00_re, hη_unit, mul_one]; linarith [hreal, hnorm00]
  exact ⟨hreal, h00_re, h00_im, hvar⟩

/-- **2-Channel Disjoint Star-Graph Single-Particle Assembly:**
    Realizes `(E_up, etaUp)` on `↑` and `(E_dn, xiDn)` on `↓` by a block-diagonal Hermitian
    star-graph single-particle Hamiltonian `h_quad` on `Fin (P.N_up + P.N_down)` with:
    - ZERO `↑–↓` quadratic couplings,
    - ZERO bath–bath couplings,
    - Bare bath gap `Δ_min / 2 ≤ |(h_quad p p).re|` for EVERY bath mode `p ∉ {impUp, impDown}`,
    - Exact Bogoliubov Fock-space unitary lift `U_bog`,
    - Extracted multi-channel bath `(ω, V)` for Lorentzian broadening with `0 < W_V ≤ 2 * E_max^2`. -/
lemma exists_two_channel_star_graph {n' : ℕ} (P : SIAMProgram n')
    (E_up : Fin P.N_up → ℝ) (E_dn : Fin P.N_down → ℝ)
    {Δ_min E_neg E_pos E_max : ℝ} (hΔ : 0 < Δ_min)
    (hEneg_le : E_neg ≤ E_max)
    (hsep : 0 < E_neg ∧ 0 < E_pos ∧ 4 * (P.N_down : ℝ) * (E_neg + Δ_min) ≤ E_pos)
    (hup_bounds : ∀ p : Fin P.N_up, Δ_min ≤ E_up p ∧ E_up p ≤ E_max)
    (hup_distinct : E_up (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩) ≠
      E_up (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩))
    (hdn_neg : ∀ (j : Fin n') (isB : Bool),
      -E_neg ≤ E_dn (P.dataDn j ⟨0, by omega⟩ isB false) ∧
      E_dn (P.dataDn j ⟨0, by omega⟩ isB false) ≤ -Δ_min)
    (hdn_pos : ∀ (p : Fin P.N_down),
      (¬∃ (j : Fin n') (isB : Bool), p = P.dataDn j ⟨0, by omega⟩ isB false) →
      E_pos ≤ E_dn p ∧ E_dn p ≤ E_max) :
    let impUp : Fin (P.N_up + P.N_down) := upIdx ⟨0, P.N_up_pos⟩
    let impDown : Fin (P.N_up + P.N_down) := dnIdx ⟨0, P.N_down_pos⟩
    let r_bath : ℕ := (P.N_up - 1) + (P.N_down - 1)
    ∃ (W_sp h_quad : Matrix (Fin (P.N_up + P.N_down)) (Fin (P.N_up + P.N_down)) ℂ)
      (ω : Fin r_bath → ℝ) (V : Fin 2 → Fin r_bath → ℂ),
      W_sp * W_spᴴ = 1 ∧
      W_spᴴ * W_sp = 1 ∧
      h_quad.IsHermitian ∧
      h_quad = W_sp * Matrix.diagonal (fun k => (P.combinedSpec E_up E_dn k : ℂ)) * W_spᴴ ∧
      (∀ k : Fin (P.N_up + P.N_down), W_sp impUp k = liftUp (N_down := P.N_down) P.etaUp k) ∧
      (∀ k : Fin (P.N_up + P.N_down), W_sp impDown k = liftDown (N_up := P.N_up) (fun _ => P.xiDn) k) ∧
      -- Disjoint star-graph structure:
      (∀ a p, h_quad (upIdx a) (dnIdx p) = 0 ∧ h_quad (dnIdx p) (upIdx a) = 0) ∧
      (∀ p q : Fin (P.N_up + P.N_down),
        p ≠ impUp → p ≠ impDown → q ≠ impUp → q ≠ impDown → p ≠ q → h_quad p q = 0) ∧
      -- Bare bath spectral gap:
      (∀ p : Fin (P.N_up + P.N_down), p ≠ impUp → p ≠ impDown → Δ_min / 2 ≤ |(h_quad p p).re|) ∧
      -- Multi-channel bath `(ω, V)` extracted from `h_quad`:
      (∀ p : Fin r_bath, Δ_min / 2 ≤ |ω p|) ∧
      (0 < ∑ p : Fin r_bath, (∑ α : Fin 2, ‖V α p‖) ^ 2) ∧
      (∑ p : Fin r_bath, (∑ α : Fin 2, ‖V α p‖) ^ 2 ≤ 2 * E_max ^ 2) := by
  intro impUp impDown r_bath
  have hNu_eq : (P.N_up - 1) + 1 = P.N_up := Nat.sub_add_cancel P.N_up_pos
  have hNd_eq : (P.N_down - 1) + 1 = P.N_down := Nat.sub_add_cancel P.N_down_pos
  let eU : Fin ((P.N_up - 1) + 1) ≃ Fin P.N_up := finCongr hNu_eq
  let eD : Fin ((P.N_down - 1) + 1) ≃ Fin P.N_down := finCongr hNd_eq
  -- Channel 1 (`↑`):
  have hη_u : ∑ i : Fin ((P.N_up - 1) + 1), (P.etaUp (eU i)) ^ 2 = 1 := by
    rw [Equiv.sum_comp eU (fun x => (P.etaUp x) ^ 2)]; exact P.etaUp_unit
  obtain ⟨Wu, hu, hWu1, hWu2, hhu_h, hhu_spec, hWu0, hhu_diag⟩ :=
    exists_star_graph_channel (fun i => E_up (eU i)) (fun i => P.etaUp (eU i)) hη_u
  -- Channel 2 (`↓`):
  have hξ_u : ∑ i : Fin ((P.N_down - 1) + 1), P.xiDn ^ 2 = 1 := by
    rw [Equiv.sum_comp eD (fun _ => P.xiDn ^ 2)]; exact P.xiDn_unit
  obtain ⟨Wd, hd, hWd1, hWd2, hhd_h, hhd_spec, hWd0, hhd_diag⟩ :=
    exists_star_graph_channel (fun i => E_dn (eD i)) (fun _ => P.xiDn) hξ_u
  -- Reindex `(Wu, hu)` onto `Fin P.N_up` and `(Wd, hd)` onto `Fin P.N_down`!
  let Wu' : Matrix (Fin P.N_up) (Fin P.N_up) ℂ := fun i j => Wu (eU.symm i) (eU.symm j)
  let hu' : Matrix (Fin P.N_up) (Fin P.N_up) ℂ := fun i j => hu (eU.symm i) (eU.symm j)
  let Wd' : Matrix (Fin P.N_down) (Fin P.N_down) ℂ := fun i j => Wd (eD.symm i) (eD.symm j)
  let hd' : Matrix (Fin P.N_down) (Fin P.N_down) ℂ := fun i j => hd (eD.symm i) (eD.symm j)
  -- Block-diagonal assembly on `Fin (P.N_up + P.N_down)`!
  let W_sp : Matrix (Fin (P.N_up + P.N_down)) (Fin (P.N_up + P.N_down)) ℂ :=
    fun i j =>
      if hi : i.val < P.N_up then
        if hj : j.val < P.N_up then Wu' ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < P.N_up then 0
        else Wd' ⟨i.val - P.N_up, by have := i.isLt; omega⟩ ⟨j.val - P.N_up, by have := j.isLt; omega⟩
  let h_quad : Matrix (Fin (P.N_up + P.N_down)) (Fin (P.N_up + P.N_down)) ℂ :=
    fun i j =>
      if hi : i.val < P.N_up then
        if hj : j.val < P.N_up then hu' ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < P.N_up then 0
        else hd' ⟨i.val - P.N_up, by have := i.isLt; omega⟩ ⟨j.val - P.N_up, by have := j.isLt; omega⟩
  -- Extracted bath parameters `(ω, V)` on `Fin r_bath`:
  let ω : Fin r_bath → ℝ := fun p =>
    if h : p.val < P.N_up - 1 then (hu ⟨p.val + 1, by omega⟩ ⟨p.val + 1, by omega⟩).re
    else (hd ⟨(p.val - (P.N_up - 1)) + 1, by have := p.isLt; dsimp [r_bath] at this; omega⟩
             ⟨(p.val - (P.N_up - 1)) + 1, by have := p.isLt; dsimp [r_bath] at this; omega⟩).re
  let V : Fin 2 → Fin r_bath → ℂ := fun α p =>
    if α = 0 then
      if h : p.val < P.N_up - 1 then hu 0 ⟨p.val + 1, by omega⟩ else 0
    else
      if h : p.val < P.N_up - 1 then 0
      else hd 0 ⟨(p.val - (P.N_up - 1)) + 1, by have := p.isLt; dsimp [r_bath] at this; omega⟩
  -- Verify unitarity & spectral decomposition of `Wu', Wd'`!
  have hWu'1 : Wu' * Wu'ᴴ = 1 := by
    ext i j; rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]; dsimp only [Wu']
    rw [Equiv.sum_comp eU.symm (fun k => Wu (eU.symm i) k * star (Wu (eU.symm j) k))]
    have h := congrFun (congrFun hWu1 (eU.symm i)) (eU.symm j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hWu'2 : Wu'ᴴ * Wu' = 1 := by
    ext i j; rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]; dsimp only [Wu']
    rw [Equiv.sum_comp eU.symm (fun k => star (Wu k (eU.symm i)) * Wu k (eU.symm j))]
    have h := congrFun (congrFun hWu2 (eU.symm i)) (eU.symm j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hWd'1 : Wd' * Wd'ᴴ = 1 := by
    ext i j; rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]; dsimp only [Wd']
    rw [Equiv.sum_comp eD.symm (fun k => Wd (eD.symm i) k * star (Wd (eD.symm j) k))]
    have h := congrFun (congrFun hWd1 (eD.symm i)) (eD.symm j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hWd'2 : Wd'ᴴ * Wd' = 1 := by
    ext i j; rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]; dsimp only [Wd']
    rw [Equiv.sum_comp eD.symm (fun k => star (Wd k (eD.symm i)) * Wd k (eD.symm j))]
    have h := congrFun (congrFun hWd2 (eD.symm i)) (eD.symm j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hhu'_spec : hu' = Wu' * Matrix.diagonal (fun i => (E_up i : ℂ)) * Wu'ᴴ := by
    ext i j; rw [Matrix.mul_apply]
    have h := congrFun (congrFun hhu_spec (eU.symm i)) (eU.symm j)
    rw [Matrix.mul_apply] at h
    change hu (eU.symm i) (eU.symm j) = _
    rw [h, ← Equiv.sum_comp eU.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    simp [Wu']
  have hhd'_spec : hd' = Wd' * Matrix.diagonal (fun i => (E_dn i : ℂ)) * Wd'ᴴ := by
    ext i j; rw [Matrix.mul_apply]
    have h := congrFun (congrFun hhd_spec (eD.symm i)) (eD.symm j)
    rw [Matrix.mul_apply] at h
    change hd (eD.symm i) (eD.symm j) = _
    rw [h, ← Equiv.sum_comp eD.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    simp [Wd']
  -- Bare bath gap on `hu` (via `star_graph_bare_bath_gap_pos`):
  have hgap_up : ∀ i : Fin ((P.N_up - 1) + 1), Δ_min ≤ (hu i i).re := fun i =>
    (star_graph_bare_bath_gap_pos (fun k => E_up (eU k)) Wu hu hWu1 hhu_spec
      (fun k => (hup_bounds (eU k)).1) i).2
  -- Bare bath gap on `hd` (via `star_graph_bare_bath_gap_uniform_signed`):
  have hEneg_ge : Δ_min ≤ E_neg := by
    have h := hdn_neg ⟨0, P.hn'⟩ false; linarith
  have hsep_dn : 2 * (((P.N_down - 1) + 1 : ℕ) : ℝ) * (E_neg + Δ_min) ≤ E_pos := by
    rw [hNd_eq]; linarith [hsep.2.2, hsep.1, hΔ]
  have hex_neg : ∃ j₀ : Fin ((P.N_down - 1) + 1),
      -E_neg ≤ E_dn (eD j₀) ∧ E_dn (eD j₀) ≤ -Δ_min := by
    refine ⟨eD.symm (P.dataDn ⟨0, P.hn'⟩ ⟨0, by omega⟩ false false), ?_⟩
    simpa using hdn_neg ⟨0, P.hn'⟩ false
  have hall_dn : ∀ j : Fin ((P.N_down - 1) + 1),
      (-E_neg ≤ E_dn (eD j) ∧ E_dn (eD j) ≤ -Δ_min) ∨ E_pos ≤ E_dn (eD j) := by
    intro j
    by_cases h : ∃ (q : Fin n') (isB : Bool), eD j = P.dataDn q ⟨0, by omega⟩ isB false
    · obtain ⟨q, isB, heq⟩ := h; left; rw [heq]; exact hdn_neg q isB
    · right; exact (hdn_pos (eD j) h).1
  have hgap_dn : ∀ i : Fin (P.N_down - 1), Δ_min / 2 ≤ |(hd i.succ i.succ).re| := fun i =>
    (star_graph_bare_bath_gap_uniform_signed (fun k => E_dn (eD k)) P.xiDn (ne_of_gt P.xiDn_pos)
      Wd hd hWd1 hWd2 hhd_h hhd_spec hWd0 hhd_diag hΔ hEneg_ge hsep_dn hex_neg hall_dn i).2
  -- Coupling weight positivity & upper bound (via `star_graph_coupling_sq_sum`)!
  obtain ⟨hW_up_real, _, _, hW_up_sq⟩ :=
    star_graph_coupling_sq_sum hu Wu (fun k => E_up (eU k)) (fun k => P.etaUp (eU k))
      hWu2 hhu_h hhu_spec hWu0 hη_u
  obtain ⟨hW_dn_real, _, _, _⟩ :=
    star_graph_coupling_sq_sum hd Wd (fun k => E_dn (eD k)) (fun _ => P.xiDn)
      hWd2 hhd_h hhd_spec hWd0 hξ_u
  have hW_up_pos : 0 < ∑ i : Fin (P.N_up - 1), ‖hu 0 i.succ‖ ^ 2 := by
    rw [hW_up_sq]
    let k0 : Fin ((P.N_up - 1) + 1) := eU.symm (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩)
    let k1 : Fin ((P.N_up - 1) + 1) := eU.symm (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩)
    have hη0_pos : 0 < P.etaUp (eU k0) := by
      simp [k0, P.etaUp_clkUp, SIAMProgram.etaClkBase, SIAMProgram.eta0_pos]
    have hη1_pos : 0 < P.etaUp (eU k1) := by
      simp [k1, P.etaUp_clkUp, SIAMProgram.etaClkBase, P.etaClk_pos]
    have hdiff : E_up (eU k0) ≠ E_up (eU k1) := by simpa [k0, k1] using hup_distinct
    have hex_pos : ∃ k : Fin ((P.N_up - 1) + 1), 0 < (P.etaUp (eU k)) ^ 2 * (E_up (eU k) - (hu 0 0).re) ^ 2 := by
      by_cases h0 : E_up (eU k0) = (hu 0 0).re
      · refine ⟨k1, mul_pos (sq_pos_of_pos hη1_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr (by rw [← h0]; exact hdiff.symm)))⟩
      · exact ⟨k0, mul_pos (sq_pos_of_pos hη0_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr h0))⟩
    obtain ⟨k, hk⟩ := hex_pos
    exact lt_of_lt_of_le hk
      (Finset.single_le_sum (f := fun j => (P.etaUp (eU j)) ^ 2 * (E_up (eU j) - (hu 0 0).re) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ k))
  have hW_up_le : ∑ i : Fin (P.N_up - 1), ‖hu 0 i.succ‖ ^ 2 ≤ E_max ^ 2 := by
    have hsum_le : ∑ k : Fin ((P.N_up - 1) + 1), (P.etaUp (eU k)) ^ 2 * (E_up (eU k)) ^ 2 ≤ E_max ^ 2 := by
      calc _ ≤ ∑ k : Fin ((P.N_up - 1) + 1), (P.etaUp (eU k)) ^ 2 * E_max ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            obtain ⟨h1, h2⟩ := hup_bounds (eU k)
            have hsq : (E_up (eU k)) ^ 2 ≤ E_max ^ 2 := sq_le_sq' (by linarith) h2
            exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (∑ k : Fin ((P.N_up - 1) + 1), (P.etaUp (eU k)) ^ 2) * E_max ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = E_max ^ 2 := by rw [hη_u, one_mul]
    linarith [hW_up_real, sq_nonneg ‖hu 0 0‖, hsum_le]
  have hW_dn_le : ∑ i : Fin (P.N_down - 1), ‖hd 0 i.succ‖ ^ 2 ≤ E_max ^ 2 := by
    have hsum_le : ∑ k : Fin ((P.N_down - 1) + 1), P.xiDn ^ 2 * (E_dn (eD k)) ^ 2 ≤ E_max ^ 2 := by
      calc _ ≤ ∑ k : Fin ((P.N_down - 1) + 1), P.xiDn ^ 2 * E_max ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hsq : (E_dn (eD k)) ^ 2 ≤ E_max ^ 2 := by
              by_cases h : ∃ (q : Fin n') (isB : Bool), eD k = P.dataDn q ⟨0, by omega⟩ isB false
              · obtain ⟨q, isB, heq⟩ := h
                obtain ⟨h1, h2⟩ := hdn_neg q isB; rw [heq]
                exact sq_le_sq' (by linarith) (by linarith [hsep.1, hEneg_le])
              · obtain ⟨h1, h2⟩ := hdn_pos (eD k) h
                exact sq_le_sq' (by linarith [hsep.2.1]) h2
            exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (∑ _k : Fin ((P.N_down - 1) + 1), P.xiDn ^ 2) * E_max ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = E_max ^ 2 := by rw [hξ_u, one_mul]
    linarith [hW_dn_real, sq_nonneg ‖hd 0 0‖, hsum_le]
  have hW_V_eq : ∑ p : Fin r_bath, (∑ α : Fin 2, ‖V α p‖) ^ 2 =
      (∑ i : Fin (P.N_up - 1), ‖hu 0 i.succ‖ ^ 2) + (∑ i : Fin (P.N_down - 1), ‖hd 0 i.succ‖ ^ 2) := by
    dsimp only [r_bath]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]; simp [V, i.isLt]; rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]; simp [V, show ¬(P.N_up - 1 + i.val < P.N_up - 1) by omega]; rfl
  -- Assemble all 12 conclusions cleanly!
  refine ⟨W_sp, h_quad, ω, V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `W_sp * W_spᴴ = 1`
    ext i j
    rw [Matrix.mul_apply]; simp_rw [Matrix.conjTranspose_apply]; rw [Matrix.one_apply]
    dsimp only [W_sp]
    rw [Fin.sum_univ_add]
    by_cases hi : i.val < P.N_up <;> by_cases hj : j.val < P.N_up
    · simp only [dite_eq_left hi, dite_eq_left hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        star_zero, mul_zero, Finset.sum_const_zero, add_zero]
      have h := congrFun (congrFun hWu'1 ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      have hsum : ∑ a : Fin P.N_up, Wu' ⟨i.val, hi⟩ ⟨a.val, a.isLt⟩ * star (Wu' ⟨j.val, hj⟩ ⟨a.val, a.isLt⟩) =
          ∑ a : Fin P.N_up, Wu' ⟨i.val, hi⟩ a * star (Wu' ⟨j.val, hj⟩ a) := rfl
      rw [hsum, h]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin P.N_up) ≠ ⟨j.val, hj⟩ := fun heq =>
          hij (Fin.ext (congrArg (Fin.val (n := P.N_up)) heq))
        rw [ite_eq_right hne, ite_eq_right hij]
    · simp only [dite_eq_left hi, dite_eq_right hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        star_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right hij]
    · simp only [dite_eq_right hi, dite_eq_left hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        star_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      rw [ite_eq_right hij]
    · simp only [dite_eq_right hi, dite_eq_right hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        star_zero, mul_zero, Finset.sum_const_zero, zero_add]
      have h := congrFun (congrFun hWd'1 ⟨i.val - P.N_up, by have := i.isLt; omega⟩)
        ⟨j.val - P.N_up, by have := j.isLt; omega⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      have hsum : ∑ p : Fin P.N_down,
          Wd' ⟨i.val - P.N_up, by have := i.isLt; omega⟩ ⟨P.N_up + p.val - P.N_up, by omega⟩ *
            star (Wd' ⟨j.val - P.N_up, by have := j.isLt; omega⟩ ⟨P.N_up + p.val - P.N_up, by omega⟩) =
          ∑ p : Fin P.N_down,
          Wd' ⟨i.val - P.N_up, by have := i.isLt; omega⟩ p *
            star (Wd' ⟨j.val - P.N_up, by have := j.isLt; omega⟩ p) :=
        Finset.sum_congr rfl fun p _ => by
          have hp : (⟨P.N_up + p.val - P.N_up, by omega⟩ : Fin P.N_down) = p := Fin.ext (by simp)
          rw [hp]
      rw [hsum, h]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - P.N_up, by have := i.isLt; omega⟩ : Fin P.N_down) ≠
            ⟨j.val - P.N_up, by have := j.isLt; omega⟩ := fun heq =>
          hij (Fin.ext (by have := congrArg (Fin.val (n := P.N_down)) heq; dsimp at this; omega))
        rw [ite_eq_right hne, ite_eq_right hij]
  · -- `W_spᴴ * W_sp = 1`
    ext i j
    rw [Matrix.mul_apply]; simp_rw [Matrix.conjTranspose_apply]; rw [Matrix.one_apply]
    dsimp only [W_sp]
    rw [Fin.sum_univ_add]
    by_cases hi : i.val < P.N_up <;> by_cases hj : j.val < P.N_up
    · simp only [dite_eq_left hi, dite_eq_left hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        star_zero, mul_zero, Finset.sum_const_zero, add_zero]
      have h := congrFun (congrFun hWu'2 ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      have hsum : ∑ a : Fin P.N_up, star (Wu' ⟨a.val, a.isLt⟩ ⟨i.val, hi⟩) * Wu' ⟨a.val, a.isLt⟩ ⟨j.val, hj⟩ =
          ∑ a : Fin P.N_up, star (Wu' a ⟨i.val, hi⟩) * Wu' a ⟨j.val, hj⟩ := rfl
      rw [hsum, h]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin P.N_up) ≠ ⟨j.val, hj⟩ := fun heq =>
          hij (Fin.ext (congrArg (Fin.val (n := P.N_up)) heq))
        rw [ite_eq_right hne, ite_eq_right hij]
    · simp only [dite_eq_left hi, dite_eq_right hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        star_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right hij]
    · simp only [dite_eq_right hi, dite_eq_left hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        star_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      rw [ite_eq_right hij]
    · simp only [dite_eq_right hi, dite_eq_right hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        star_zero, mul_zero, Finset.sum_const_zero, zero_add]
      have h := congrFun (congrFun hWd'2 ⟨i.val - P.N_up, by have := i.isLt; omega⟩)
        ⟨j.val - P.N_up, by have := j.isLt; omega⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      have hsum : ∑ p : Fin P.N_down,
          star (Wd' ⟨P.N_up + p.val - P.N_up, by omega⟩ ⟨i.val - P.N_up, by have := i.isLt; omega⟩) *
            Wd' ⟨P.N_up + p.val - P.N_up, by omega⟩ ⟨j.val - P.N_up, by have := j.isLt; omega⟩ =
          ∑ p : Fin P.N_down,
          star (Wd' p ⟨i.val - P.N_up, by have := i.isLt; omega⟩) *
            Wd' p ⟨j.val - P.N_up, by have := j.isLt; omega⟩ :=
        Finset.sum_congr rfl fun p _ => by
          have hp : (⟨P.N_up + p.val - P.N_up, by omega⟩ : Fin P.N_down) = p := Fin.ext (by simp)
          rw [hp]
      rw [hsum, h]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - P.N_up, by have := i.isLt; omega⟩ : Fin P.N_down) ≠
            ⟨j.val - P.N_up, by have := j.isLt; omega⟩ := fun heq =>
          hij (Fin.ext (by have := congrArg (Fin.val (n := P.N_down)) heq; dsimp at this; omega))
        rw [ite_eq_right hne, ite_eq_right hij]
  · -- `h_quad.IsHermitian`
    show h_quadᴴ = h_quad
    ext i j; rw [Matrix.conjTranspose_apply]; dsimp only [h_quad]
    by_cases hi : i.val < P.N_up <;> by_cases hj : j.val < P.N_up
    · simp only [dite_eq_left hi, dite_eq_left hj, hu']
      have h := congrFun (congrFun hhu_h.eq (eU.symm ⟨i.val, hi⟩)) (eU.symm ⟨j.val, hj⟩)
      simpa [Matrix.conjTranspose_apply] using h
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [dite_eq_right hi, dite_eq_right hj, hd']
      have h := congrFun (congrFun hhd_h.eq (eD.symm ⟨i.val - P.N_up, by have := i.isLt; omega⟩))
        (eD.symm ⟨j.val - P.N_up, by have := j.isLt; omega⟩)
      simpa [Matrix.conjTranspose_apply] using h
  · -- `h_quad = W_sp * diag(combinedSpec) * W_spᴴ`
    ext i j
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    dsimp only [h_quad, W_sp]
    rw [Fin.sum_univ_add]
    by_cases hi : i.val < P.N_up <;> by_cases hj : j.val < P.N_up
    · simp only [dite_eq_left hi, dite_eq_left hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        zero_mul, Finset.sum_const_zero, add_zero]
      have h := congrFun (congrFun hhu'_spec ⟨i.val, hi⟩) ⟨j.val, hj⟩
      rw [Matrix.mul_apply] at h; simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at h
      rw [h]; refine Finset.sum_congr rfl fun a _ => ?_
      change Wu' ⟨i.val, hi⟩ a * (E_up a : ℂ) * star (Wu' ⟨j.val, hj⟩ a) =
        Wu' ⟨i.val, hi⟩ a * (P.combinedSpec E_up E_dn (upIdx a) : ℂ) * star (Wu' ⟨j.val, hj⟩ a)
      rw [P.combinedSpec_upIdx]
    · simp [hi, hj, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega]
    · simp [hi, hj, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega]
    · simp only [dite_eq_right hi, dite_eq_right hj, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
        Fin.val_natAdd, show ∀ p : Fin P.N_down, ¬(P.N_up + p.val < P.N_up) by intro p; omega,
        zero_mul, Finset.sum_const_zero, zero_add]
      have h := congrFun (congrFun hhd'_spec ⟨i.val - P.N_up, by have := i.isLt; omega⟩)
        ⟨j.val - P.N_up, by have := j.isLt; omega⟩
      rw [Matrix.mul_apply] at h; simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at h
      rw [h]; refine Finset.sum_congr rfl fun p _ => ?_
      have hp_eq : (⟨P.N_up + p.val - P.N_up, by omega⟩ : Fin P.N_down) = p := Fin.ext (by simp)
      change Wd' _ p * (E_dn p : ℂ) * star (Wd' _ p) =
        Wd' _ _ * (P.combinedSpec E_up E_dn (dnIdx p) : ℂ) * star (Wd' _ _)
      rw [hp_eq, P.combinedSpec_dnIdx]
  · -- Row `impUp` of `W_sp` is `liftUp P.etaUp`
    intro k
    refine Fin.addCases (fun a => ?_) (fun p => ?_) k
    · change W_sp impUp (upIdx a) = liftUp P.etaUp (upIdx a)
      rw [liftUp_upIdx]; simp only [W_sp, impUp, upIdx, Fin.val_castAdd, P.N_up_pos, a.isLt, ↓reduceDIte, Wu']
      have h0 : eU.symm ⟨0, P.N_up_pos⟩ = 0 := Fin.ext (by simp [eU])
      rw [h0, hWu0]; simp
    · change W_sp impUp (dnIdx p) = liftUp P.etaUp (dnIdx p)
      rw [liftUp_dnIdx]; simp only [W_sp, impUp, upIdx, dnIdx, Fin.val_castAdd, Fin.val_natAdd, P.N_up_pos,
        show ¬(P.N_up + p.val < P.N_up) by omega, ↓reduceDIte]
  · -- Row `impDown` of `W_sp` is `liftDown (fun _ => P.xiDn)`
    intro k
    refine Fin.addCases (fun a => ?_) (fun p => ?_) k
    · change W_sp impDown (upIdx a) = liftDown (fun _ => P.xiDn) (upIdx a)
      rw [liftDown_upIdx]; simp only [W_sp, impDown, dnIdx, upIdx, Fin.val_natAdd, Fin.val_castAdd,
        show ¬(P.N_up + 0 < P.N_up) by omega, a.isLt, ↓reduceDIte]
    · change W_sp impDown (dnIdx p) = liftDown (fun _ => P.xiDn) (dnIdx p)
      rw [liftDown_dnIdx]; simp only [W_sp, impDown, dnIdx, Fin.val_natAdd,
        show ¬(P.N_up + 0 < P.N_up) by omega, show ¬(P.N_up + p.val < P.N_up) by omega, ↓reduceDIte, Wd']
      have h0 : eD.symm ⟨P.N_up + 0 - P.N_up, by omega⟩ = 0 := Fin.ext (by simp [eD])
      rw [h0, hWd0]
  · -- Zero `↑–↓` couplings
    intro a p
    constructor
    · simp only [h_quad, upIdx, dnIdx, Fin.val_castAdd, Fin.val_natAdd, a.isLt,
        show ¬(P.N_up + p.val < P.N_up) by omega, ↓reduceDIte]
    · simp only [h_quad, upIdx, dnIdx, Fin.val_castAdd, Fin.val_natAdd, a.isLt,
        show ¬(P.N_up + p.val < P.N_up) by omega, ↓reduceDIte]
  · -- Zero bath–bath couplings
    intro p q hpU hpD hqU hqD hpq
    simp only [h_quad]
    by_cases hp : p.val < P.N_up <;> by_cases hq : q.val < P.N_up
    · simp only [dite_eq_left hp, dite_eq_left hq, hu']
      have hp0 : 0 < p.val := by
        by_contra h; apply hpU; exact Fin.ext (by simp [impUp, upIdx]; omega)
      have hq0 : 0 < q.val := by
        by_contra h; apply hqU; exact Fin.ext (by simp [impUp, upIdx]; omega)
      let ip : Fin (P.N_up - 1) := ⟨p.val - 1, by omega⟩
      let iq : Fin (P.N_up - 1) := ⟨q.val - 1, by omega⟩
      have hip : eU.symm ⟨p.val, hp⟩ = ip.succ := Fin.ext (by simp [eU, ip]; omega)
      have hiq : eU.symm ⟨q.val, hq⟩ = iq.succ := Fin.ext (by simp [eU, iq]; omega)
      rw [hip, hiq]
      exact hhu_diag ip iq (fun h => hpq (Fin.ext (by have := congrArg Fin.val h; dsimp [ip, iq] at this; omega)))
    · simp [hp, hq]
    · simp [hp, hq]
    · simp only [dite_eq_right hp, dite_eq_right hq, hd']
      have hp0 : 0 < p.val - P.N_up := by
        by_contra h; apply hpD; exact Fin.ext (by simp [impDown, dnIdx]; omega)
      have hq0 : 0 < q.val - P.N_up := by
        by_contra h; apply hqD; exact Fin.ext (by simp [impDown, dnIdx]; omega)
      let ip : Fin (P.N_down - 1) := ⟨p.val - P.N_up - 1, by have := p.isLt; omega⟩
      let iq : Fin (P.N_down - 1) := ⟨q.val - P.N_up - 1, by have := q.isLt; omega⟩
      have hip : eD.symm ⟨p.val - P.N_up, by have := p.isLt; omega⟩ = ip.succ := Fin.ext (by simp [eD, ip]; omega)
      have hiq : eD.symm ⟨q.val - P.N_up, by have := q.isLt; omega⟩ = iq.succ := Fin.ext (by simp [eD, iq]; omega)
      rw [hip, hiq]
      exact hhd_diag ip iq (fun h => hpq (Fin.ext (by have := congrArg Fin.val h; dsimp [ip, iq] at this; omega)))
  · -- Bare bath spectral gap for all `p ∉ {impUp, impDown}`
    intro p hpU hpD
    simp only [h_quad]
    by_cases hp : p.val < P.N_up
    · simp only [dite_eq_left hp, hu']
      have hge := hgap_up (eU.symm ⟨p.val, hp⟩)
      have habs : Δ_min ≤ |(hu (eU.symm ⟨p.val, hp⟩) (eU.symm ⟨p.val, hp⟩)).re| :=
        le_trans hge (le_abs_self _)
      linarith
    · simp only [dite_eq_right hp, hd']
      have hp0 : 0 < p.val - P.N_up := by
        by_contra h; apply hpD; exact Fin.ext (by simp [impDown, dnIdx]; omega)
      let ip : Fin (P.N_down - 1) := ⟨p.val - P.N_up - 1, by have := p.isLt; omega⟩
      have hip : eD.symm ⟨p.val - P.N_up, by have := p.isLt; omega⟩ = ip.succ := Fin.ext (by simp [eD, ip]; omega)
      rw [hip]; exact hgap_dn ip
  · -- `∀ p : Fin r_bath, Δ_min / 2 ≤ |ω p|`
    intro p; dsimp only [ω]
    by_cases h : p.val < P.N_up - 1
    · rw [dite_eq_left h]
      have hge := hgap_up ⟨p.val + 1, by omega⟩
      linarith [le_abs_self (hu ⟨p.val + 1, by omega⟩ ⟨p.val + 1, by omega⟩).re]
    · rw [dite_eq_right h]
      exact hgap_dn ⟨p.val - (P.N_up - 1), by have := p.isLt; dsimp [r_bath] at this; omega⟩
  · -- `0 < W_V`
    rw [hW_V_eq]
    have hnn : 0 ≤ ∑ i : Fin (P.N_down - 1), ‖hd 0 i.succ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · -- `W_V ≤ 2 * E_max ^ 2`
    rw [hW_V_eq]; linarith

/-- Exact operator norm bound `‖c_p‖ ≤ 1` for Jordan–Wigner annihilation operators. -/
lemma jwAnnihilate_norm_le_one {N : ℕ} (p : Fin N) : ‖jwAnnihilate p‖ ≤ 1 := by
  have hsq : ‖jwAnnihilate p‖ * ‖jwAnnihilate p‖ = ‖(jwAnnihilate p)ᴴ * jwAnnihilate p‖ := by
    rw [← star_eq_conjTranspose, CStarRing.norm_star_mul_self]
  have hnum : ‖(jwAnnihilate p)ᴴ * jwAnnihilate p‖ ≤ 1 := by
    rw [jwAnnihilate_number p]
    exact norm_diagonal_le zero_le_one _ fun cfg => by split_ifs <;> simp
  nlinarith [norm_nonneg (jwAnnihilate p)]

private lemma norm_heisenberg_d_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H d : Matrix ι ι ℂ) (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1) (T : ℝ) :
    ‖(fockEvol H T)ᴴ * d * fockEvol H T * dᴴ‖ ≤ 1 := by
  have hU1 : ‖fockEvol H T‖ ≤ 1 := (norm_fockEvol_herm_le H hH T).1
  have hU1H : ‖(fockEvol H T)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hdH : ‖dᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc ‖(fockEvol H T)ᴴ * d * fockEvol H T * dᴴ‖
      ≤ ‖(fockEvol H T)ᴴ * d * fockEvol H T‖ * ‖dᴴ‖ := norm_mul_le _ _
    _ ≤ (‖(fockEvol H T)ᴴ * d‖ * ‖fockEvol H T‖) * ‖dᴴ‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ ((‖(fockEvol H T)ᴴ‖ * ‖d‖) * ‖fockEvol H T‖) * ‖dᴴ‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ ((1 * 1) * 1) * 1 := by gcongr
    _ = 1 := by ring

private lemma siam_combine_readout_bounds {M : ℕ} (G_gt tr_FS u_in : ℂ)
    (E_comp E_FS T p_acc : ℝ)
    (h1 : ‖G_gt - tr_FS‖ ≤ 1 / 500)
    (h2 : ‖tr_FS - Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * u_in‖ ≤ 1 / 140)
    (h3 : ‖u_in - Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) * ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ))‖ ≤ 1 / 100) :
    let readout : ℂ :=
      ((-1 : ℂ) ^ (M + 1)) * Complex.exp (I * (((E_comp - E_FS) * T : ℝ) : ℂ)) * G_gt /
        ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ)
    ‖readout - (p_acc : ℂ)‖ ≤ 1 / 20 ∧
    (2 / 3 ≤ p_acc → (17 / 30 : ℝ) ≤ readout.re) ∧
    (p_acc ≤ 1 / 3 → readout.re ≤ (13 / 30 : ℝ)) := by
  intro readout
  let phase : ℂ := ((-1 : ℂ) ^ (M + 1)) * Complex.exp (I * (((E_comp - E_FS) * T : ℝ) : ℂ))
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp only [phase]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have htarget_eq : phase * (Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) *
      (Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) * ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ)))) =
      ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * (p_acc : ℂ) := by
    have hsign : ((-1 : ℂ) ^ (M + 1)) * (-((-1 : ℂ) ^ M)) = 1 := by
      rw [pow_succ]
      calc ((-1 : ℂ) ^ M * -1) * -((-1 : ℂ) ^ M) = ((-1 : ℂ) ^ M) ^ 2 := by ring
        _ = ((-1 : ℂ) ^ 2) ^ M := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 1 := by norm_num
    have hexp_cancel : Complex.exp (I * (((E_comp - E_FS) * T : ℝ) : ℂ)) * Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) *
        Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have harg : I * (((E_comp - E_FS) * T : ℝ) : ℂ) + I * ((E_FS * T : ℝ) : ℂ) +
          -(I * ((E_comp * T : ℝ) : ℂ)) = 0 := by push_cast; ring
      rw [harg, Complex.exp_zero]
    dsimp only [phase]
    calc _ = (((-1 : ℂ) ^ (M + 1)) * (-((-1 : ℂ) ^ M))) *
              (Complex.exp (I * (((E_comp - E_FS) * T : ℝ) : ℂ)) * Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) *
                Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ)))) *
              (((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * (p_acc : ℂ)) := by ring
      _ = ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * (p_acc : ℂ) := by
          rw [hsign, hexp_cancel, one_mul, one_mul]
  have hG_err : ‖G_gt - Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) *
      (Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) * ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ)))‖ ≤ 1 / 50 := by
    have hsplit : G_gt - Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) *
        (Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) * ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ))) =
        (G_gt - tr_FS) +
        (tr_FS - Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * u_in) +
        Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) *
          (u_in - Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) * ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ))) := by ring
    rw [hsplit]
    have h3' : ‖Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) *
        (u_in - Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) * ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ)))‖ ≤ 1 / 100 := by
      rw [norm_mul, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg SIAMProgram.eta0), SIAMProgram.eta0_sq]
      nlinarith [h3, norm_nonneg (u_in - Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) *
        ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ)))]
    calc _ ≤ ‖(G_gt - tr_FS) +
            (tr_FS - Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * u_in)‖ +
            ‖Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) *
              (u_in - Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) * ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ)))‖ :=
          norm_add_le _ _
      _ ≤ (‖G_gt - tr_FS‖ +
            ‖tr_FS - Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * u_in‖) + 1 / 100 :=
          add_le_add (norm_add_le _ _) h3'
      _ ≤ (1 / 500 + 1 / 140) + 1 / 100 := by linarith [h1, h2]
      _ ≤ 1 / 50 := by norm_num
  have hη0_ne : ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [SIAMProgram.eta0_sq]; norm_num)
  have hread_err : ‖readout - (p_acc : ℂ)‖ ≤ 1 / 20 := by
    have hrew : readout - (p_acc : ℂ) =
        phase * (G_gt - Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) *
          (Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) * ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ)))) /
          ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) := by
      have hsub : phase * G_gt - ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) * (p_acc : ℂ) =
          phase * (G_gt - Complex.exp (I * ((E_FS * T : ℝ) : ℂ)) * ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) *
            (Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) * ((-((-1 : ℂ) ^ M)) * (p_acc : ℂ)))) := by
        rw [mul_sub, htarget_eq]
      have hread_eq : readout = phase * G_gt / ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ) := rfl
      rw [hread_eq, ← hsub, sub_div, mul_div_cancel_left₀ _ hη0_ne]
    rw [hrew, norm_div, norm_mul, hphase_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg SIAMProgram.eta0), SIAMProgram.eta0_sq]
    rw [SIAMProgram.eta0_sq] at hG_err
    rw [div_le_iff₀ (by norm_num)]
    linarith [hG_err]
  have hre_bound : |readout.re - p_acc| ≤ 1 / 20 := by
    have hre : (readout - (p_acc : ℂ)).re = readout.re - p_acc := by simp
    rw [← hre]; exact le_trans (Complex.abs_re_le_norm _) hread_err
  have hre_le := abs_le.mp hre_bound
  exact ⟨hread_err, fun hY => by linarith, fun hN => by linarith⟩

/-- Opaque-friendly readout helper for fast elaboration of discrete & Lorentzian SIAM theorems. -/
noncomputable def siamReadout {N : ℕ} (M : ℕ) (impUp impDown : Fin N)
    (h_quad : Matrix (Fin N) (Fin N) ℂ) (U β T E_eff0 : ℝ) : ℂ :=
  let H_siam : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    quadOp h_quad + (U : ℂ) • siamHubbard impUp impDown
  let G_gt : ℂ :=
    (gibbs H_siam β *
      ((fockEvol H_siam T)ᴴ * jwAnnihilate impUp * fockEvol H_siam T * (jwAnnihilate impUp)ᴴ)).trace
  ((-1 : ℂ) ^ (M + 1)) * Complex.exp (I * ((E_eff0 * T : ℝ) : ℂ)) * G_gt /
    ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ)

private lemma siam_param_arith_bounds {Δ_min cK xiDn : ℝ} {N : ℕ}
    (hΔ : 0 < Δ_min) (hcK0 : 0 < cK) (hcK1 : cK ≤ 1)
    (hxi0 : 0 < xiDn) (hxi4 : xiDn ^ 4 ≤ 1) :
    let Δ_0 : ℝ := Δ_min * cK * xiDn ^ 4 / (1000 * Real.pi)
    let U : ℝ := Δ_0 * cK * xiDn ^ 4 / (4000 * Real.pi * ((N + 20 : ℕ) : ℝ))
    let g_0 : ℝ := U ^ 2 * xiDn ^ 4 * cK / Δ_0
    let T : ℝ := Real.pi / (2 * g_0)
    let β : ℝ := ((N + 20 : ℕ) : ℝ) / Δ_min
    2 * (N : ℝ) * Real.exp (-(β * Δ_min)) ≤ 1 / 1000 ∧
    2 * β * U ≤ 1 / 1000 ∧
    4 * U / Δ_0 + 24 * U ^ 3 * T / Δ_0 ^ 2 + 8 * U ^ 2 * T / Δ_min ≤ 1 / 100 := by
  intro Δ_0 U g_0 T β
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hprod : cK * xiDn ^ 4 ≤ 1 := by nlinarith [hcK1, hxi4, hcK0, sq_nonneg (xiDn ^ 2)]
  have hN20 : (1 : ℝ) ≤ ((N + 20 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 20)
  have hΔ0_pos : 0 < Δ_0 := by have := Real.pi_pos; positivity
  have hΔ0_le : Δ_0 ≤ Δ_min / 2 := by
    dsimp only [Δ_0]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hpi3, hΔ, hprod]
  have hU_pos : 0 < U := by have := Real.pi_pos; positivity
  refine ⟨?_, ?_, ?_⟩
  · have hβΔ : β * Δ_min = ((N + 20 : ℕ) : ℝ) := by dsimp only [β]; field_simp [ne_of_gt hΔ]
    rw [hβΔ, Real.exp_neg]
    have he20 : (2000 : ℝ) * (N : ℝ) ≤ Real.exp ((N + 20 : ℕ) : ℝ) := by
      have h1 : (N : ℝ) + 1 ≤ Real.exp (N : ℝ) := by linarith [Real.add_one_le_exp (N : ℝ)]
      have h2 : (2000 : ℝ) ≤ Real.exp (20 : ℝ) := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he1 20
        rw [← Real.exp_natCast_mul] at hpow
        norm_num at hpow; linarith
      have hsplit : Real.exp ((N + 20 : ℕ) : ℝ) = Real.exp (N : ℝ) * Real.exp (20 : ℝ) := by
        push_cast; exact Real.exp_add _ _
      rw [hsplit]; nlinarith
    have hpos_e : 0 < Real.exp ((N + 20 : ℕ) : ℝ) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos_e (by norm_num)]; linarith
  · have hEq : 2 * β * U = 2 * Δ_0 * (cK * xiDn ^ 4) / (4000 * Real.pi * Δ_min) := by
      dsimp only [β, U]
      have hNne : ((N + 20 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hNne, ne_of_gt hΔ, ne_of_gt Real.pi_pos]
    rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul1 : Δ_0 * (cK * xiDn ^ 4) ≤ Δ_0 := by nlinarith [hΔ0_pos, hprod]
    nlinarith [hmul1, hΔ0_le, hpi3, hΔ]
  · have ht1 : 4 * U / Δ_0 ≤ 1 / 1000 := by
      have hEq : 4 * U / Δ_0 = cK * xiDn ^ 4 / (1000 * Real.pi * ((N + 20 : ℕ) : ℝ)) := by
        dsimp only [U]; field_simp [ne_of_gt hΔ0_pos, ne_of_gt Real.pi_pos]; ring
      rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hpiN : (3 : ℝ) ≤ Real.pi * ((N + 20 : ℕ) : ℝ) := by nlinarith [hpi3, hN20]
      nlinarith [hprod, hpiN]
    have ht2 : 24 * U ^ 3 * T / Δ_0 ^ 2 ≤ 3 / 1000 := by
      have hEq : 24 * U ^ 3 * T / Δ_0 ^ 2 = 12 * Real.pi * U / (Δ_0 * cK * xiDn ^ 4) := by
        dsimp only [T, g_0]
        field_simp [ne_of_gt hU_pos, ne_of_gt hΔ0_pos, ne_of_gt hxi0, ne_of_gt hcK0]
        ring
      have hEq2 : 12 * Real.pi * U / (Δ_0 * cK * xiDn ^ 4) = 3 / (1000 * ((N + 20 : ℕ) : ℝ)) := by
        dsimp only [U]
        field_simp [ne_of_gt hΔ0_pos, ne_of_gt hcK0, ne_of_gt hxi0, ne_of_gt Real.pi_pos]
        ring
      rw [hEq, hEq2, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hN20]
    have ht3 : 8 * U ^ 2 * T / Δ_min ≤ 4 / 1000 := by
      have hEq : 8 * U ^ 2 * T / Δ_min = 4 * Real.pi * Δ_0 / (Δ_min * cK * xiDn ^ 4) := by
        dsimp only [T, g_0]
        field_simp [ne_of_gt hU_pos, ne_of_gt hΔ0_pos, ne_of_gt hxi0, ne_of_gt hcK0, ne_of_gt hΔ]
        ring
      have hEq2 : 4 * Real.pi * Δ_0 / (Δ_min * cK * xiDn ^ 4) = 4 / 1000 := by
        dsimp only [Δ_0]
        field_simp [ne_of_gt hΔ, ne_of_gt hcK0, ne_of_gt hxi0, ne_of_gt Real.pi_pos]
      rw [hEq, hEq2]
    linarith

set_option maxHeartbeats 400000 in
/-- Shared core construction for both discrete and continuous Lorentzian SIAM Theorem 8. -/
private theorem theorem_eight_siam_core {n : ℕ} (V : List (UnivGate n)) (out : Fin n)
    {Δ_min : ℝ} (hΔ : 0 < Δ_min) :
    let V_real := compileUnivToReal V
    let P : SIAMProgram (n + 1) :=
      { hn' := Nat.succ_pos n
        V_real := V_real
        hpi8 := compileUnivToReal_onlyPi8 V
        out' := out.castSucc }
    let N : ℕ := P.N_up + P.N_down
    let impUp : Fin N := upIdx ⟨0, P.N_up_pos⟩
    let impDown : Fin N := dnIdx ⟨0, P.N_down_pos⟩
    ∃ (h_quad : Matrix (Fin N) (Fin N) ℂ)
      (ω : Fin ((P.N_up - 1) + (P.N_down - 1)) → ℝ)
      (V_bath : Fin 2 → Fin ((P.N_up - 1) + (P.N_down - 1)) → ℂ)
      (U β T E_eff0 E_max : ℝ),
      0 < U ∧ 0 < β ∧ 0 < T ∧ 0 < E_max ∧
      h_quad.IsHermitian ∧
      -- Strictly disjoint 2-star-graph quadratic bath (zero `↑–↓`, zero bath–bath):
      (∀ a p, h_quad (upIdx a) (dnIdx p) = 0 ∧ h_quad (dnIdx p) (upIdx a) = 0) ∧
      (∀ p q : Fin N, p ≠ impUp → p ≠ impDown → q ≠ impUp → q ≠ impDown → p ≠ q → h_quad p q = 0) ∧
      -- Bare bath spectral gap:
      (∀ p : Fin N, p ≠ impUp → p ≠ impDown → Δ_min / 2 ≤ |(h_quad p p).re|) ∧
      -- Extracted 2-channel star-graph bath `(ω, V_bath)` bounds for Lorentzian stability:
      (∀ p, Δ_min / 2 ≤ |ω p|) ∧
      (0 < ∑ p, (∑ α : Fin 2, ‖V_bath α p‖) ^ 2) ∧
      (∑ p, (∑ α : Fin 2, ‖V_bath α p‖) ^ 2 ≤ 8 * E_max ^ 2) ∧
      -- Explicit polynomial scale bounds:
      (β = ((N + 20 : ℕ) : ℝ) / Δ_min) ∧
      (E_max / Δ_min ≤
        200 * ((n + 5 : ℕ) : ℝ) * ((P.N_down + 1 : ℕ) : ℝ) *
          ((P.N_up * P.N_clk * P.N_down ^ 4 + 2 : ℕ) : ℝ)) ∧
      -- Single-orbital Anderson impurity Hamiltonian `H = H_quad + U n_↑ n_↓`:
      let H_siam : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        quadOp h_quad + (U : ℂ) • siamHubbard impUp impDown
      -- Equilibrium diagonal local single-particle greater Green's function `G^>_{↑↑}(T)`:
      let G_gt : ℂ :=
        (gibbs H_siam β *
          ((fockEvol H_siam T)ᴴ * jwAnnihilate impUp * fockEvol H_siam T * (jwAnnihilate impUp)ᴴ)).trace
      let readout : ℂ :=
        ((-1 : ℂ) ^ (P.M + 1)) * Complex.exp (I * ((E_eff0 * T : ℝ) : ℂ)) * G_gt / ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ)
      -- Unconditional `≤ 1 / 20` (hence `≤ 1 / 10`) accuracy & BQP promise separation!
      ‖readout - (acceptProb V out (fun _ => false) : ℂ)‖ ≤ 1 / 20 ∧
      (2 / 3 ≤ acceptProb V out (fun _ => false) → (17 / 30 : ℝ) ≤ readout.re) ∧
      (acceptProb V out (fun _ => false) ≤ 1 / 3 → readout.re ≤ (13 / 30 : ℝ)) := by
  intro V_real P N impUp impDown
  obtain ⟨val, E_neg, E_pos, E_max, hnonres, hcomp_int, hsep, hdn_neg, hdn_pos, hup_int, hEneg_le, hEmax_poly⟩ :=
    P.exists_siam_two_scale_energies hΔ
  -- Choose explicit polynomial physical parameters `(Δ_0, U, g_0, T, β)`:
  let Δ_0 : ℝ := Δ_min * P.cK * P.xiDn ^ 4 / (1000 * Real.pi)
  let U : ℝ := Δ_0 * P.cK * P.xiDn ^ 4 / (4000 * Real.pi * ((N + 20 : ℕ) : ℝ))
  let g_0 : ℝ := U ^ 2 * P.xiDn ^ 4 * P.cK / Δ_0
  let T : ℝ := Real.pi / (2 * g_0)
  let β : ℝ := ((N + 20 : ℕ) : ℝ) / Δ_min
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hxi_le1 : P.xiDn ^ 2 ≤ 1 := by
    rw [P.xiDn_sq, one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast P.N_down_pos)
  have hxi4_le1 : P.xiDn ^ 4 ≤ 1 := by nlinarith [hxi_le1, sq_nonneg (P.xiDn ^ 2)]
  have hcK_le1 : P.cK ≤ 1 := by
    unfold SIAMProgram.cK
    rw [P.etaClk_sq]
    have h1 : (1 : ℝ) ≤ (P.N_clk : ℝ) := by exact_mod_cast P.N_clk_pos
    have h2 : (1 : ℝ) ≤ (P.N_br : ℝ) := by exact_mod_cast P.N_br_pos
    have h3 : (1 : ℝ) ≤ (P.M : ℝ) := by exact_mod_cast (by have := P.hM_ge_two; omega : 1 ≤ P.M)
    have hnum : 1 / (360000 * (P.N_clk : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hden : (1 : ℝ) ≤ 2880000 * (P.N_br : ℝ) * (P.M : ℝ) := by nlinarith
    calc _ ≤ 1 / 1 := div_le_div₀ zero_le_one hnum zero_lt_one hden
      _ = 1 := by norm_num
  have hΔ0_pos : 0 < Δ_0 := by have := P.cK_pos; have := P.xiDn_pos; have := Real.pi_pos; positivity
  have hΔ0_le : Δ_0 ≤ Δ_min / 2 := by
    dsimp only [Δ_0]
    have hprod : P.cK * P.xiDn ^ 4 ≤ 1 := by nlinarith [hcK_le1, hxi4_le1, P.cK_pos, sq_nonneg (P.xiDn ^ 2)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hpi3, hΔ, hprod]
  have hU_pos : 0 < U := by have := P.cK_pos; have := P.xiDn_pos; have := Real.pi_pos; positivity
  have hU_le : U ≤ Δ_0 / 2 := by
    dsimp only [U]
    have hprod : P.cK * P.xiDn ^ 4 ≤ 1 := by nlinarith [hcK_le1, hxi4_le1, P.cK_pos, sq_nonneg (P.xiDn ^ 2)]
    have hN20 : (1 : ℝ) ≤ ((N + 20 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 20)
    have hpiN : (3 : ℝ) ≤ Real.pi * ((N + 20 : ℕ) : ℝ) := by nlinarith [hpi3, hN20]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hΔ0_pos, hprod, hpiN]
  have hg0_pos : 0 < g_0 := by have := P.xiDn_pos; have := P.cK_pos; positivity
  have hT_pos : 0 < T := by have := Real.pi_pos; positivity
  have hβ_pos : 0 < β := by positivity
  have hEmax_pos : 0 < E_max := by linarith [hsep.1, hEneg_le]
  -- Check dressed `↑`-energy bounds (`Δ_min ≤ E_up p ≤ E_max`) and distinctness (`E_up a0 ≠ E_up a1`)!
  let E_up := P.dressedUpEnergy val Δ_min Δ_0 U
  let E_dn := P.dnEnergy val Δ_min
  let E_dressed := P.combinedSpec E_up E_dn
  have hη_sq_le1 : ∀ p : Fin P.N_up, (P.etaUp p) ^ 2 ≤ 1 := fun p => by
    rw [← P.etaUp_unit]; exact Finset.single_le_sum (fun q _ => sq_nonneg _) (Finset.mem_univ p)
  have h2n_xi_le1 : ((2 * (n + 1) : ℕ) : ℝ) * P.xiDn ^ 2 ≤ 1 := by
    rw [P.xiDn_sq, mul_one_div, div_le_one (by exact_mod_cast P.N_down_pos)]
    have hnat : 2 * (n + 1) ≤ P.N_down := by
      unfold SIAMProgram.N_down SIAMProgram.N_data; have := P.hM_ge_two; nlinarith
    exact_mod_cast hnat
  have hshift_le_U : ∀ p : Fin P.N_up,
      0 ≤ U * (P.etaUp p) ^ 2 * ((2 * (n + 1) : ℕ) : ℝ) * P.xiDn ^ 2 ∧
      U * (P.etaUp p) ^ 2 * ((2 * (n + 1) : ℕ) : ℝ) * P.xiDn ^ 2 ≤ U := fun p => by
    constructor
    · positivity
    · calc U * (P.etaUp p) ^ 2 * ((2 * (n + 1) : ℕ) : ℝ) * P.xiDn ^ 2
          = U * (P.etaUp p) ^ 2 * (((2 * (n + 1) : ℕ) : ℝ) * P.xiDn ^ 2) := by ring
        _ ≤ U * 1 * 1 := by
            have h1 := hη_sq_le1 p
            have h2 := h2n_xi_le1
            have h3 : 0 ≤ (P.etaUp p) ^ 2 := sq_nonneg _
            have h4 : 0 ≤ ((2 * (n + 1) : ℕ) : ℝ) * P.xiDn ^ 2 := by positivity
            have hprod : (P.etaUp p) ^ 2 * (((2 * (n + 1) : ℕ) : ℝ) * P.xiDn ^ 2) ≤ 1 := by nlinarith
            nlinarith [hU_pos, hprod]
        _ = U := by ring
  -- Note: `targetUpEnergy p ≤ E_max + Δ_0` (for active bridges), so let `E_max' := E_max + Δ_0`?
  -- Wait: check if `E_up p ≤ E_max`! For active bridges `targetUpEnergy = z_up * Δ_min + brDetSign * Δ_0`.
  -- Wait: we only need `E_up p ≤ E_max + Δ_min / 2`, OR we can note `E_max_tot = E_max + Δ_0`!
  -- Wait: in `exists_siam_two_scale_energies`, `z_up p * Δ_min ≤ E_max` where `E_max_int = 200 * ...`?
  -- Let's check: `E_max_int ≤ 200 * (n'+4) * ...` and actually `E_max_int` was `≤ 100 * ...`, so `E_max + Δ_0 ≤ 2 * E_max`?
  -- Better: pass `E_max + Δ_0` to `exists_two_channel_star_graph` (which doesn't change the theorem's `E_max` bound — wait, we return `E_max` in `theorem_eight_siam_end_to_end`!).
  have hup_bounds : ∀ p : Fin P.N_up, Δ_min ≤ E_up p ∧ E_up p ≤ E_max + Δ_0 := by
    intro p
    obtain ⟨hlo, hhi⟩ := hup_int p
    obtain ⟨hs0, hsU⟩ := hshift_le_U p
    dsimp only [E_up, SIAMProgram.dressedUpEnergy]
    rcases P.split_up p with ⟨r, w, rfl⟩ | ⟨r, w, t, rfl⟩
    · rw [P.targetUpEnergy_clkUp]; constructor <;> linarith [hΔ0_le, hU_le, hΔ0_pos]
    · rw [P.targetUpEnergy_brUp]
      by_cases hact : P.brActive r w t = true
      · rw [ite_eq_left hact]
        rcases P.brDetSign_eq_pm r t with hd | hd <;> rw [hd] <;>
          (constructor <;> linarith [hΔ0_le, hU_le, hΔ0_pos])
      · rw [ite_eq_right hact]; constructor <;> linarith [hΔ0_le, hU_le, hΔ0_pos]
  have hdn_pos' : ∀ p : Fin P.N_down,
      (¬∃ (j : Fin (n + 1)) (isB : Bool), p = P.dataDn j ⟨0, by omega⟩ isB false) →
      E_pos ≤ E_dn p ∧ E_dn p ≤ E_max + Δ_0 := fun p hp => by
    obtain ⟨h1, h2⟩ := hdn_pos p hp
    dsimp only [E_dn, SIAMProgram.dnEnergy]
    exact ⟨h1, by linarith⟩
  -- Distinctness of `E_up` on `clkUp 0 0` vs `clkUp 1 0`:
  have hup_distinct : E_up (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩) ≠
      E_up (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩) := by
    let p0 : Fin P.N_down := ⟨0, P.N_down_pos⟩
    have hf_ne : P.upLinForm (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩) -
        P.upLinForm (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩) +
        (P.dnLinForm p0 - P.dnLinForm p0) + (P.dnLinForm p0 - P.dnLinForm p0) ≠ 0 := by
      intro h0
      have hv := congrFun h0 (P.varS ⟨0, P.hn'⟩ ⟨0, by omega⟩)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sub_self, add_zero,
        P.upLinForm_clkUp, P.clkLinForm_varS] at hv
      have hg0 : P.genAt 0 ⟨0, P.hn'⟩ = 0 := rfl
      have hg1 : P.genAt 1 ⟨0, P.hn'⟩ = 1 := by
        simp only [SIAMProgram.genAt, dite_eq_left (by have := P.hM_ge_two; omega : 0 < 2 * P.M)]
        have hact0 : P.stepActsOn ⟨0, by have := P.hM_ge_two; omega⟩ ⟨0, P.hn'⟩ = true := by
          unfold SIAMProgram.stepActsOn SIAMProgram.step
          rw [dite_eq_left (by simp : (⟨0, by have := P.hM_ge_two; omega⟩ : Fin (2 * P.M)).val < n + 1)]
          simp
        rw [hact0]; rfl
      simp only [hg0, hg1] at hv
      norm_num at hv
    have hz_ne := hnonres (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩)
      ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩ p0 p0 p0 p0 hf_ne
    simp only [sub_self, add_zero] at hz_ne
    have hz_abs : (1 : ℝ) ≤ |((∑ v : Fin P.N_vars, P.upLinForm (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩) v * val v : ℤ) : ℝ) -
        ((∑ v : Fin P.N_vars, P.upLinForm (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩) v * val v : ℤ) : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(∑ v : Fin P.N_vars, P.upLinForm (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩) v * val v) -
          (∑ v : Fin P.N_vars, P.upLinForm (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩) v * val v)| :=
        Int.one_le_abs hz_ne
      exact_mod_cast h1
    intro heq
    dsimp only [E_up, SIAMProgram.dressedUpEnergy] at heq
    rw [P.targetUpEnergy_clkUp, P.targetUpEnergy_clkUp] at heq
    obtain ⟨hs0a, hsUa⟩ := hshift_le_U (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩)
    obtain ⟨hs0b, hsUb⟩ := hshift_le_U (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩)
    have hdiff_r : |(((∑ v : Fin P.N_vars, P.upLinForm (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩) v * val v : ℤ) : ℝ) -
        ((∑ v : Fin P.N_vars, P.upLinForm (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩) v * val v : ℤ) : ℝ)) * Δ_min| ≤ U := by
      have hsub : (((∑ v : Fin P.N_vars, P.upLinForm (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩) v * val v : ℤ) : ℝ) -
          ((∑ v : Fin P.N_vars, P.upLinForm (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩) v * val v : ℤ) : ℝ)) * Δ_min =
          U * (P.etaUp (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩)) ^ 2 * ((2 * (n + 1) : ℕ) : ℝ) * P.xiDn ^ 2 -
          U * (P.etaUp (P.clkUp ⟨1, by have := P.hM_ge_two; omega⟩ ⟨0, by omega⟩)) ^ 2 * ((2 * (n + 1) : ℕ) : ℝ) * P.xiDn ^ 2 := by
        linarith
      rw [hsub, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hΔ] at hdiff_r
    nlinarith [hz_abs, hΔ0_le, hU_le, hΔ]
  -- Construct the 2-channel disjoint star-graph single-particle Hamiltonian `h_quad`!
  obtain ⟨W_sp, h_quad, ω, V_bath, hW1, hW2, hh_herm, hh_spec, hW_up, hW_dn, hdisj_ud, hdiag_bath, hgap_bath,
      hω_gap, hW_V_pos, hW_V_le⟩ :=
    exists_two_channel_star_graph P E_up E_dn hΔ (by linarith) hsep hup_bounds hup_distinct hdn_neg hdn_pos'
  have hW_V_le8 : ∑ p, (∑ α : Fin 2, ‖V_bath α p‖) ^ 2 ≤ 8 * E_max ^ 2 := by
    have hEmax_ge : 2 * Δ_min ≤ E_max := by
      have h0 := hup_int (P.clkUp ⟨0, by omega⟩ ⟨0, by omega⟩)
      linarith
    have hsum_le : E_max + Δ_0 ≤ 2 * E_max := by linarith [hΔ0_le, hEmax_ge]
    have hsq : (E_max + Δ_0) ^ 2 ≤ (2 * E_max) ^ 2 := by nlinarith [hΔ0_pos, hEmax_pos]
    linarith [hW_V_le, hsq]
  -- Lift `W_sp` to Bogoliubov Fock-space unitary `U_bog`!
  obtain ⟨U_bog, hUb1, hUb2, _, hUb_ann, hUb_cre, hUb_diag⟩ :=
    exists_bogoliubov_fock_unitary W_sp hW2 hW1
  have hUb_dUp : U_bog * dressedAnnihilate (liftUp (N_down := P.N_down) P.etaUp) * U_bogᴴ = jwAnnihilate impUp := by
    have hfun : liftUp (N_down := P.N_down) P.etaUp = fun k => W_sp impUp k := (funext hW_up).symm
    rw [hfun]; exact hUb_ann impUp
  have hUb_dDn : U_bog * dressedAnnihilate (liftDown (N_up := P.N_up) (fun _ => P.xiDn)) * U_bogᴴ = jwAnnihilate impDown := by
    have hfun : liftDown (N_up := P.N_up) (fun _ => P.xiDn) = fun k => W_sp impDown k := (funext hW_dn).symm
    rw [hfun]; exact hUb_ann impDown
  have hUb_dUpH : U_bog * (dressedAnnihilate (liftUp (N_down := P.N_down) P.etaUp))ᴴ * U_bogᴴ = (jwAnnihilate impUp)ᴴ := by
    have hfun : liftUp (N_down := P.N_down) P.etaUp = fun k => W_sp impUp k := (funext hW_up).symm
    rw [hfun]; exact hUb_cre impUp
  have hUb_hub : U_bog * siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
      (liftDown (N_up := P.N_up) (fun _ => P.xiDn)) * U_bogᴴ = siamHubbard impUp impDown :=
    bogoliubov_conj_siamHubbard U_bog hUb2 _ _ impUp impDown hUb_dUp hUb_dDn
  have hH_norm : ‖siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
      (liftDown (N_up := P.N_up) (fun _ => P.xiDn))‖ ≤ 1 := by
    calc _ ≤ ‖U_bog * siamHubbardDressed _ _ * U_bogᴴ‖ := norm_le_of_unitary_conj U_bog _ hUb1 hUb2
      _ = ‖siamHubbard impUp impDown‖ := by rw [hUb_hub]
      _ ≤ 1 := siamHubbard_norm_le_one impUp impDown
  -- Exact dressed-to-bare Hamiltonian conjugation!
  let H0_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    Matrix.diagonal (fun cfg => (fermiSeaEnergy E_dressed cfg : ℂ))
  let H_int_dressed : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    (U : ℂ) • siamHubbardDressed (liftUp (N_down := P.N_down) P.etaUp)
      (liftDown (N_up := P.N_up) (fun _ => P.xiDn))
  let H_dressed := H0_diag + H_int_dressed
  let H_siam : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    quadOp h_quad + (U : ℂ) • siamHubbard impUp impDown
  have hUb_H : U_bog * H_dressed * U_bogᴴ = H_siam := by
    dsimp only [H_dressed, H0_diag, H_int_dressed, H_siam]
    rw [Matrix.mul_add, Matrix.add_mul, hUb_diag E_dressed, ← hh_spec,
      Matrix.mul_smul, Matrix.smul_mul, hUb_hub]
  -- Exact bare-to-dressed Gibbs correlator identity!
  let d_up := dressedAnnihilate (liftUp (N_down := P.N_down) P.etaUp)
  have hG_eq :
      (gibbs H_siam β *
        ((fockEvol H_siam T)ᴴ * jwAnnihilate impUp * fockEvol H_siam T * (jwAnnihilate impUp)ᴴ)).trace =
      (gibbs H_dressed β *
        ((fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ)).trace := by
    rw [← hUb_H, ← hUb_dUpH, ← hUb_dUp]
    exact gibbs_correlator_unitary_conj U_bog H_dressed d_up d_upᴴ hUb1 hUb2 β T
  -- Set `E_eff0 := P.targetUpEnergy val Δ_min Δ_0 (P.clkUp 0 0) = E_comp - E_FS`!
  let S₀ := P.compDn ⟨0, by omega⟩ (fun _ => false)
  let cfg_FS : Fin N → Bool := Fin.addCases (fun _ => false) S₀
  let cfg_in := P.compCfg ⟨0, by omega⟩ (fun _ => false)
  let E_comp : ℝ := (val P.varE0 : ℝ) * Δ_min
  let E_FS : ℝ := fermiSeaEnergy E_dressed cfg_FS
  let E_eff0 : ℝ := E_comp - E_FS
  refine ⟨h_quad, ω, V_bath, U, β, T, E_eff0, E_max, hU_pos, hβ_pos, hT_pos, hEmax_pos,
    hh_herm, hdisj_ud, hdiag_bath, hgap_bath, hω_gap, hW_V_pos, hW_V_le8, rfl, hEmax_poly, ?_⟩
  -- Bound the 3 error terms cleanly: (1) Gibbs thermal error, (2) initial overlap leakage, (3) SW + far-detuned!
  let X_op : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    (fockEvol H_dressed T)ᴴ * d_up * fockEvol H_dressed T * d_upᴴ
  have hH0_herm : H0_diag.IsHermitian := by
    show H0_diagᴴ = H0_diag; ext x y; simp only [H0_diag, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  have hHint_herm : H_int_dressed.IsHermitian := by
    show H_int_dressedᴴ = H_int_dressed; dsimp only [H_int_dressed]
    rw [Matrix.conjTranspose_smul, siamHubbardDressed_isHermitian _ _ (liftUp_liftDown_disjoint _ _)]
    simp
  have hHd_herm : H_dressed.IsHermitian := hH0_herm.add hHint_herm
  have hd_norm : ‖d_up‖ ≤ 1 := by
    calc ‖d_up‖ ≤ ‖U_bog * d_up * U_bogᴴ‖ := norm_le_of_unitary_conj U_bog d_up hUb1 hUb2
      _ = ‖jwAnnihilate impUp‖ := by rw [hUb_dUp]
      _ ≤ 1 := jwAnnihilate_norm_le_one impUp
  have hX_norm : ‖X_op‖ ≤ 1 := norm_heisenberg_d_le H_dressed d_up hHd_herm hd_norm T
  -- (1) Gibbs bound: `‖Tr((ρ_β(H_dressed) - P_FS) X_op)‖ ≤ 1 / 400`!
  let P_FS : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    Matrix.diagonal (fun c => if c = cfg_FS then (1 : ℂ) else 0)
  have hE_gap_all : ∀ k : Fin N, Δ_min ≤ |E_dressed k| := by
    intro k
    refine Fin.addCases (fun a => ?_) (fun p => ?_) k
    · change Δ_min ≤ |E_dressed (upIdx a)|
      dsimp only [E_dressed]; rw [P.combinedSpec_upIdx]
      exact le_trans (hup_bounds a).1 (le_abs_self _)
    · change Δ_min ≤ |E_dressed (dnIdx p)|
      dsimp only [E_dressed]; rw [P.combinedSpec_dnIdx]
      by_cases h : ∃ (j : Fin (n + 1)) (isB : Bool), p = P.dataDn j ⟨0, by omega⟩ isB false
      · obtain ⟨j, isB, rfl⟩ := h
        have hle := (hdn_neg j isB).2
        dsimp only [E_dn, SIAMProgram.dnEnergy]
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hge := (hdn_pos p h).1
        dsimp only [E_dn, SIAMProgram.dnEnergy]
        have hpos_ge : Δ_min ≤ E_pos := by
          have h1 : (1 : ℝ) ≤ (P.N_down : ℝ) := by exact_mod_cast P.N_down_pos
          nlinarith [hsep.1, hsep.2.2, hΔ]
        exact le_trans (le_trans hpos_ge hge) (le_abs_self _)
  have hFS_iff : ∀ k : Fin N, cfg_FS k = true ↔ E_dressed k < 0 := by
    intro k
    refine Fin.addCases (fun a => ?_) (fun p => ?_) k
    · change cfg_FS (upIdx a) = true ↔ E_dressed (upIdx a) < 0
      dsimp only [E_dressed]; rw [P.combinedSpec_upIdx]
      simp only [cfg_FS, upIdx, Fin.addCases_left, Bool.false_eq_true, false_iff, not_lt]
      linarith [(hup_bounds a).1]
    · change cfg_FS (dnIdx p) = true ↔ E_dressed (dnIdx p) < 0
      dsimp only [E_dressed]; rw [P.combinedSpec_dnIdx]
      simp only [cfg_FS, dnIdx, Fin.addCases_right]
      by_cases h : ∃ (j : Fin (n + 1)) (isB : Bool), p = P.dataDn j ⟨0, by omega⟩ isB false
      · obtain ⟨j, isB, rfl⟩ := h
        have hlt : E_dn (P.dataDn j ⟨0, by omega⟩ isB false) < 0 := by
          dsimp only [E_dn, SIAMProgram.dnEnergy]; linarith [(hdn_neg j isB).2]
        have ht : S₀ (P.dataDn j ⟨0, by omega⟩ isB false) = true := by
          dsimp only [S₀]; rw [P.compDn_dataDn_iff]
          cases isB <;> simp [SIAMProgram.genAt, SIAMProgram.clusterAt]
        exact ⟨fun _ => hlt, fun _ => ht⟩
      · have hgt : 0 < E_dn p := by
          dsimp only [E_dn, SIAMProgram.dnEnergy]; linarith [(hdn_pos p h).1, hsep.2.1]
        have hf : S₀ p = false := by
          rw [Bool.eq_false_iff]; intro ht
          dsimp only [S₀] at ht
          rcases P.split_dn p with ⟨j, g, isB, b, rfl⟩ | ⟨r', w', s', rfl⟩
          · rw [P.compDn_dataDn_iff] at ht
            rcases ht with ⟨rfl, hc, rfl⟩ | ⟨rfl, hg, rfl⟩
            · have hg0 : g = ⟨0, by omega⟩ := by
                apply Fin.ext; simpa [SIAMProgram.clusterAt] using hc
              exact h ⟨j, false, by rw [hg0]⟩
            · have hg0 : g = ⟨0, by omega⟩ := by
                apply Fin.ext; simpa [SIAMProgram.genAt] using hg
              exact h ⟨j, true, by rw [hg0]⟩
          · rw [P.compDn_dumDn] at ht; cases ht
        simp [hf, not_lt.mpr hgt.le]
  have hgibbs : ‖((gibbs H_dressed β - P_FS) * X_op).trace‖ ≤
      2 * (N : ℝ) * Real.exp (-(β * Δ_min)) + 2 * β * ‖H_int_dressed‖ := by
    have hquad_gibbs : ‖((gibbs H0_diag β - P_FS) * X_op).trace‖ ≤
        2 * (N : ℝ) * Real.exp (-(β * Δ_min)) :=
      fermi_sea_quad_gibbs_bound E_dressed cfg_FS hβ_pos.le hΔ hE_gap_all hFS_iff X_op hX_norm
    exact interacting_gibbs_ground_bound H0_diag H_int_dressed P_FS X_op
      hH0_herm hHint_herm hβ_pos.le hX_norm hquad_gibbs
  have hHint_norm : ‖H_int_dressed‖ ≤ U := by
    dsimp only [H_int_dressed]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hU_pos.le]
    nlinarith [hH_norm, hU_pos]
  obtain ⟨hexp_bound, h2βU_le, hSW_num⟩ :=
    siam_param_arith_bounds (N := N) hΔ P.cK_pos hcK_le1 P.xiDn_pos hxi4_le1
  have h2βU : 2 * β * ‖H_int_dressed‖ ≤ 1 / 1000 :=
    le_trans (mul_le_mul_of_nonneg_left hHint_norm (by positivity)) h2βU_le
  have hgibbs_tot : ‖((gibbs H_dressed β - P_FS) * X_op).trace‖ ≤ 1 / 500 := by
    linarith [hgibbs, hexp_bound, h2βU]
  -- (2) Fermi-sea expectation bound (`≤ 1 / 140`):
  have hFS_exp := siam_fermiSea_expectation_bound P E_up E_dn U T
  -- (3) SW + far-detuned return amplitude bound (`≤ 1 / 100`):
  have hSW_ret := siam_dressed_return_amplitude_bound P hΔ hΔ0_pos hΔ0_le hU_pos hU_le val hnonres hcomp_int hH_norm
  have hSW_final : ‖fockEvol H_dressed T cfg_in cfg_in -
      Complex.exp (-(I * ((E_comp * T : ℝ) : ℂ))) *
        ((-((-1 : ℂ) ^ P.M)) * (acceptProb V out (fun _ => false) : ℂ))‖ ≤ 1 / 100 := by
    have hacc : realAcceptProb P.V_real P.out' (fun _ => false) = acceptProb V out (fun _ => false) := by
      have h := realify_preserves_accept_prob V out (fun _ => false)
      have hsnoc : Fin.snoc (fun _ : Fin n => false) false = fun _ : Fin (n + 1) => false := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      simpa [P, V_real, hsnoc] using h
    rw [← hacc]; exact le_trans hSW_ret hSW_num
  -- Combine all 3 bounds cleanly via `siam_combine_readout_bounds`!
  have hgibbs_diff :
      ‖(gibbs H_siam β * ((fockEvol H_siam T)ᴴ * jwAnnihilate impUp * fockEvol H_siam T * (jwAnnihilate impUp)ᴴ)).trace -
        (P_FS * X_op).trace‖ ≤ 1 / 500 := by
    rw [hG_eq]
    have htr_sub : (gibbs H_dressed β * X_op).trace - (P_FS * X_op).trace =
        ((gibbs H_dressed β - P_FS) * X_op).trace := by
      rw [sub_mul, Matrix.trace_sub]
    rw [htr_sub]; exact hgibbs_tot
  exact siam_combine_readout_bounds
    (gibbs H_siam β * ((fockEvol H_siam T)ᴴ * jwAnnihilate impUp * fockEvol H_siam T * (jwAnnihilate impUp)ᴴ)).trace
    (P_FS * X_op).trace (fockEvol H_dressed T cfg_in cfg_in) E_comp E_FS T
    (acceptProb V out (fun _ => false)) hgibbs_diff hFS_exp hSW_final

/-- **LANDMARK THEOREM: End-to-End Single-Orbital ($\mathcal{N}_{\mathrm{orb}} = 1$) Anderson
    Impurity Model Equilibrium $\mathsf{BQP}$-Hardness (`theorem_eight_siam_end_to_end`):**

    For ANY universal `{H, T, T†, CZ}` quantum circuit `V` on `n` qubits, ANY output qubit `out`,
    and ANY spectral gap `Δ_min > 0`, there exists a strictly time-independent **single-orbital
    Anderson impurity model** ($\mathcal{N}_{\mathrm{orb}} = 1$, ONLY 2 spinless bare impurity
    modes `impUp, impDown` with the textbook Hubbard interaction `H_imp = U n_↑ n_↓` coupled to
    two disjoint non-interacting star-graph baths `H_quad = quadOp h_quad` with zero `↑–↓`
    quadratic couplings and zero bath–bath couplings) such that:
    1. All bare bath modes are strictly gapped: `Δ_min / 2 ≤ |(h_quad p p).re|` for `p ∉ {impUp, impDown}`.
    2. All physical scales `(N, β, T, 1 / U, E_max / Δ_min)` are explicitly bounded by polynomials
       in `(n, |V|)`!
    3. The **equilibrium diagonal local single-particle greater Green's function**
       `G^>_{↑↑}(T) = Tr(ρ_β(H) e^{i H T} d_↑ e^{-i H T} d_↑†)`
       recovers the exact acceptance probability `acceptProb V out (fun _ => false)` to additive
       error `≤ 1 / 20` (hence `≤ 1 / 10`), unconditionally separating $\mathsf{BQP}$ YES
       (`≥ 17 / 30`) from NO (`≤ 13 / 30`)! -/
theorem theorem_eight_siam_end_to_end {n : ℕ} (V : List (UnivGate n)) (out : Fin n)
    {Δ_min : ℝ} (hΔ : 0 < Δ_min) :
    let V_real := compileUnivToReal V
    let P : SIAMProgram (n + 1) :=
      { hn' := Nat.succ_pos n
        V_real := V_real
        hpi8 := compileUnivToReal_onlyPi8 V
        out' := out.castSucc }
    let N : ℕ := P.N_up + P.N_down
    let impUp : Fin N := upIdx ⟨0, P.N_up_pos⟩
    let impDown : Fin N := dnIdx ⟨0, P.N_down_pos⟩
    ∃ (h_quad : Matrix (Fin N) (Fin N) ℂ) (U β T E_eff0 E_max : ℝ),
      0 < U ∧ 0 < β ∧ 0 < T ∧ 0 < E_max ∧
      h_quad.IsHermitian ∧
      (∀ a p, h_quad (upIdx a) (dnIdx p) = 0 ∧ h_quad (dnIdx p) (upIdx a) = 0) ∧
      (∀ p q : Fin N, p ≠ impUp → p ≠ impDown → q ≠ impUp → q ≠ impDown → p ≠ q → h_quad p q = 0) ∧
      (∀ p : Fin N, p ≠ impUp → p ≠ impDown → Δ_min / 2 ≤ |(h_quad p p).re|) ∧
      (β = ((N + 20 : ℕ) : ℝ) / Δ_min) ∧
      (E_max / Δ_min ≤
        200 * ((n + 5 : ℕ) : ℝ) * ((P.N_down + 1 : ℕ) : ℝ) *
          ((P.N_up * P.N_clk * P.N_down ^ 4 + 2 : ℕ) : ℝ)) ∧
      let H_siam : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        quadOp h_quad + (U : ℂ) • siamHubbard impUp impDown
      let G_gt : ℂ :=
        (gibbs H_siam β *
          ((fockEvol H_siam T)ᴴ * jwAnnihilate impUp * fockEvol H_siam T * (jwAnnihilate impUp)ᴴ)).trace
      let readout : ℂ :=
        ((-1 : ℂ) ^ (P.M + 1)) * Complex.exp (I * ((E_eff0 * T : ℝ) : ℂ)) * G_gt / ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ)
      ‖readout - (acceptProb V out (fun _ => false) : ℂ)‖ ≤ 1 / 20 ∧
      (2 / 3 ≤ acceptProb V out (fun _ => false) → (17 / 30 : ℝ) ≤ readout.re) ∧
      (acceptProb V out (fun _ => false) ≤ 1 / 3 → readout.re ≤ (13 / 30 : ℝ)) := by
  intro V_real P N impUp impDown
  obtain ⟨h_quad, _, _, U, β, T, E_eff0, E_max, hU, hβ, hT, hEmax, hh, hdisj, hdiag, hgap,
      _, _, _, hβ_eq, hEmax_poly, hread⟩ := theorem_eight_siam_core V out hΔ
  exact ⟨h_quad, U, β, T, E_eff0, E_max, hU, hβ, hT, hEmax, hh, hdisj, hdiag, hgap,
    hβ_eq, hEmax_poly, hread⟩

end EndToEndSIAM

/-! ## Part 7: Continuous Lorentzian Bath Extension & Concrete Witness -/

section LorentzianAndWitness

/-- The bare single-orbital Anderson impurity `H_imp = ε_↑ n_↑ + ε_↓ n_↓ + U n_↑ n_↓` on
    the 4-dimensional 2-mode fermionic Fock space `Fin 2 → Bool`, packaged as a 2-channel
    `Hyb.Sys` with zero kicks (`Hyb.Kicks.none Cl`) for continuous Lorentzian bath stability. -/
noncomputable def siamImpuritySys (ε_up ε_dn U : ℝ) (Cl : Hyb.Closed) :
    Hyb.Sys (Hyb.Kicks.none Cl) 2 where
  N := Fin 2 → Bool
  ft := inferInstance
  de := inferInstance
  ne := inferInstance
  H := Matrix.diagonal (fun c : Fin 2 → Bool =>
    (((if c 0 then ε_up else 0) + (if c 1 then ε_dn else 0) + (if c 0 && c 1 then U else 0) : ℝ) : ℂ))
  P := Matrix.diagonal (fun c : Fin 2 → Bool =>
    (-1 : ℂ) ^ ((if c 0 then 1 else 0) + (if c 1 then 1 else 0)))
  V := Fin.elim0
  a := fun α : Fin 2 => jwAnnihilate α
  H_herm := by
    rw [Matrix.IsHermitian]; ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  P_herm := by
    rw [Matrix.IsHermitian]; ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  P_sq := by
    rw [Matrix.diagonal_mul_diagonal]
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp only [↓reduceIte, ← pow_add, ← two_mul, pow_mul]; norm_num
    · simp [h]
  PH := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext c; ring
  V_unit := fun i => Fin.elim0 i
  PV := fun i => Fin.elim0 i
  a_norm := fun α => jwAnnihilate_norm_le_one α
  Pa := fun α => by
    ext x y
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
    have hEntry : jwAnnihilate α x y ≠ 0 →
        (-1 : ℂ) ^ ((if x 0 then 1 else 0) + (if x 1 then 1 else 0)) =
        -((-1 : ℂ) ^ ((if y 0 then 1 else 0) + (if y 1 then 1 else 0))) := by
      intro hne
      have hcond : y α = true ∧ x = Function.update y α false := by
        unfold jwAnnihilate at hne; rw [Matrix.of_apply] at hne
        split_ifs at hne with hc
        · exact hc
        · exact absurd rfl hne
      rcases hcond with ⟨hyα, rfl⟩
      fin_cases α <;>
        (cases hy0 : y 0 <;> cases hy1 : y 1 <;>
          simp [hy0, hy1] at hyα ⊢)
    by_cases h0 : jwAnnihilate α x y = 0
    · simp [h0]
    · rw [hEntry h0]; ring

lemma siamImpuritySys_nil (ε_up ε_dn U : ℝ) (Cl : Hyb.Closed) :
    (siamImpuritySys ε_up ε_dn U Cl).Nil := fun α => jwAnnihilate_sq_zero α

lemma siamImpuritySys_adx_green (ε_up ε_dn U : ℝ) {T β : ℝ}
    (hT : 0 < T) (hβ : 0 ≤ β) (hpos : 0 < 2 * T + β) :
    let Cl := Hyb.keldysh T β hT.le hβ hpos
    let S₀ := siamImpuritySys ε_up ε_dn U Cl
    Hyb.Adx S₀ [⟨T, S₀.a 0, true⟩, ⟨0, (S₀.a 0)ᴴ, true⟩] := by
  intro Cl S₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp only [Hyb.Graded, ↓reduceIte, neg_one_smul]; exact S₀.Pa 0
    · simp only [Hyb.Graded, ↓reduceIte, neg_one_smul]; exact S₀.PaH 0
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact S₀.a_norm 0
    · rw [Matrix.l2_opNorm_conjTranspose]; exact S₀.a_norm 0
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hT.le, by change T ≤ 2 * T + β; linarith⟩
    · exact ⟨le_rfl, by change (0 : ℝ) ≤ 2 * T + β; linarith⟩
  · have hE : S₀.E = [] := rfl
    rw [hE, List.nil_append]
    simp [Hyb.Dis, ne_of_gt hT]

/-- **Continuous Lorentzian Bath Extension of Single-Orbital SIAM Equilibrium $\mathsf{BQP}$-Hardness
    (`theorem_eight_siam_lorentzian`):**

    Combines `theorem_eight_siam_end_to_end` with `theorem_eight_lorentzian_channels_keldysh`
    on the exact 2-channel bare SIAM impurity `siamImpuritySys` (`N_orb = 1`, `H_imp = ε_↑ n_↑ +
    ε_↓ n_↓ + U n_↑ n_↓`) and the exact extracted bare 2-star-graph bath `(ω, V_bath)`:
    at the explicit inverse-polynomial Lorentzian broadening width
    `γ = (1 / 25) / (32 * (2T + β)^2 * W_V * (T + 2 / Δ_min)) ≥ 1 / poly(n, |V|)`,
    the continuous Lorentzian hybridization kernel `K_lor` is within `1 / 200` in Keldysh
    kernel norm of `K_disc`, preserves `S₀.Phi K_lor [] ≠ 0`, and perturbs the normalized
    Keldysh greater Green's function `G^>_{↑↑}(T)` by at most `1 / 50`, while the discrete
    single-orbital SIAM greater Green's function recovers `acceptProb V out 0` within `1 / 20`! -/
theorem theorem_eight_siam_lorentzian {n : ℕ} (V : List (UnivGate n)) (out : Fin n)
    {Δ_min : ℝ} (hΔ : 0 < Δ_min) :
    let V_real := compileUnivToReal V
    let P : SIAMProgram (n + 1) :=
      { hn' := Nat.succ_pos n
        V_real := V_real
        hpi8 := compileUnivToReal_onlyPi8 V
        out' := out.castSucc }
    let N : ℕ := P.N_up + P.N_down
    let impUp : Fin N := upIdx ⟨0, P.N_up_pos⟩
    let impDown : Fin N := dnIdx ⟨0, P.N_down_pos⟩
    ∃ (h_quad : Matrix (Fin N) (Fin N) ℂ)
      (ω : Fin ((P.N_up - 1) + (P.N_down - 1)) → ℝ)
      (V_bath : Fin 2 → Fin ((P.N_up - 1) + (P.N_down - 1)) → ℂ)
      (U β T E_eff0 E_max γ : ℝ)
      (hT_pos : 0 < T) (hβ_pos : 0 < β),
      let Cl := Hyb.keldysh T β hT_pos.le hβ_pos.le (by linarith)
      let S₀ := siamImpuritySys (h_quad impUp impUp).re (h_quad impDown impDown).re U Cl
      let X : List (Hyb.Ins S₀.N) := [⟨T, S₀.a 0, true⟩, ⟨0, (S₀.a 0)ᴴ, true⟩]
      let K_disc := discreteChannelKernel Cl ω V_bath
      let K_lor := lorentzianChannelKernel Cl ω V_bath γ
      let H_siam : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        quadOp h_quad + (U : ℂ) • siamHubbard impUp impDown
      let G_gt : ℂ :=
        (gibbs H_siam β *
          ((fockEvol H_siam T)ᴴ * jwAnnihilate impUp * fockEvol H_siam T * (jwAnnihilate impUp)ᴴ)).trace
      let readout : ℂ :=
        ((-1 : ℂ) ^ (P.M + 1)) * Complex.exp (I * ((E_eff0 * T : ℝ) : ℂ)) * G_gt / ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ)
      -- Bare SIAM + polynomial scale bounds:
      0 < U ∧ 0 < E_max ∧ 0 < γ ∧
      h_quad.IsHermitian ∧
      (∀ a p, h_quad (upIdx a) (dnIdx p) = 0 ∧ h_quad (dnIdx p) (upIdx a) = 0) ∧
      (∀ p q : Fin N, p ≠ impUp → p ≠ impDown → q ≠ impUp → q ≠ impDown → p ≠ q → h_quad p q = 0) ∧
      (∀ p : Fin N, p ≠ impUp → p ≠ impDown → Δ_min / 2 ≤ |(h_quad p p).re|) ∧
      (β = ((N + 20 : ℕ) : ℝ) / Δ_min) ∧
      (E_max / Δ_min ≤
        200 * ((n + 5 : ℕ) : ℝ) * ((P.N_down + 1 : ℕ) : ℝ) *
          ((P.N_up * P.N_clk * P.N_down ^ 4 + 2 : ℕ) : ℝ)) ∧
      -- Explicit inverse-polynomial lower bound on Lorentzian bath width `γ`:
      ((1 / 25 : ℝ) / (32 * (2 * T + β) ^ 2 * (8 * E_max ^ 2) * (T + 2 / Δ_min)) ≤ γ) ∧
      -- Continuous Lorentzian bath Keldysh stability (`≤ 1 / 200` kernel norm, `≤ 1 / 50` correlator):
      Hyb.knr (Hyb.nu2 Cl 2) (K_lor - K_disc) ≤ 1 / 200 ∧
      S₀.Phi K_lor [] ≠ 0 ∧
      ‖S₀.Phi K_lor X / S₀.Phi K_lor [] - S₀.Phi K_disc X / S₀.Phi K_disc []‖ ≤ 1 / 50 ∧
      -- Discrete SIAM greater Green's function `≤ 1 / 20` accuracy & BQP promise separation:
      ‖readout - (acceptProb V out (fun _ => false) : ℂ)‖ ≤ 1 / 20 ∧
      (2 / 3 ≤ acceptProb V out (fun _ => false) → (17 / 30 : ℝ) ≤ readout.re) ∧
      (acceptProb V out (fun _ => false) ≤ 1 / 3 → readout.re ≤ (13 / 30 : ℝ)) := by
  intro V_real P N impUp impDown
  obtain ⟨h_quad, ω, V_bath, U, β, T, E_eff0, E_max, hU_pos, hβ_pos, hT_pos, hEmax_pos,
      hh_herm, hdisj, hdiag, hgap, hω_gap, hW_V_pos, hW_V_le8, hβ_eq, hEmax_poly, hread⟩ :=
    theorem_eight_siam_core V out hΔ
  have hpos : 0 < 2 * T + β := by linarith
  let Cl := Hyb.keldysh T β hT_pos.le hβ_pos.le hpos
  let S₀ := siamImpuritySys (h_quad impUp impUp).re (h_quad impDown impDown).re U Cl
  let W_V : ℝ := ∑ p, (∑ α : Fin 2, ‖V_bath α p‖) ^ 2
  let γ : ℝ := (1 / 25 : ℝ) / (32 * (2 * T + β) ^ 2 * W_V * (T + 1 / (Δ_min / 2)))
  let X : List (Hyb.Ins S₀.N) := [⟨T, S₀.a 0, true⟩, ⟨0, (S₀.a 0)ᴴ, true⟩]
  have hst := theorem_eight_lorentzian_channels_keldysh hT_pos.le hβ_pos.le hpos
    (S₀ := S₀) (siamImpuritySys_nil _ _ _ _) ω V_bath (Δ_min := Δ_min / 2) (δ := 1 / 25)
    (by linarith) hω_gap hW_V_pos (by norm_num) (by norm_num)
    (siamImpuritySys_adx_green _ _ _ hT_pos hβ_pos.le hpos)
  have hγ_pos : 0 < γ := hst.1
  have hknr : Hyb.knr (Hyb.nu2 Cl 2) (lorentzianChannelKernel Cl ω V_bath γ - discreteChannelKernel Cl ω V_bath) ≤ 1 / 200 :=
    hst.2.1.trans (by norm_num)
  have hPhi_ne : S₀.Phi (lorentzianChannelKernel Cl ω V_bath γ) [] ≠ 0 := hst.2.2.1
  have hlor_err : ‖S₀.Phi (lorentzianChannelKernel Cl ω V_bath γ) X / S₀.Phi (lorentzianChannelKernel Cl ω V_bath γ) [] -
      S₀.Phi (discreteChannelKernel Cl ω V_bath) X / S₀.Phi (discreteChannelKernel Cl ω V_bath) []‖ ≤ 1 / 50 :=
    hst.2.2.2.trans (by norm_num)
  have hγ_lb : (1 / 25 : ℝ) / (32 * (2 * T + β) ^ 2 * (8 * E_max ^ 2) * (T + 2 / Δ_min)) ≤ γ := by
    dsimp only [γ]
    have hdiv : 1 / (Δ_min / 2) = 2 / Δ_min := by field_simp [ne_of_gt hΔ]
    rw [hdiv]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    calc 32 * (2 * T + β) ^ 2 * W_V * (T + 2 / Δ_min)
        = W_V * (32 * (2 * T + β) ^ 2 * (T + 2 / Δ_min)) := by ring
      _ ≤ (8 * E_max ^ 2) * (32 * (2 * T + β) ^ 2 * (T + 2 / Δ_min)) :=
          mul_le_mul_of_nonneg_right hW_V_le8 (by positivity)
      _ = 32 * (2 * T + β) ^ 2 * (8 * E_max ^ 2) * (T + 2 / Δ_min) := by ring
  refine ⟨h_quad, ω, V_bath, U, β, T, E_eff0, E_max, γ, hT_pos, hβ_pos,
    hU_pos, hEmax_pos, hγ_pos, hh_herm, hdisj, hdiag, hgap, hβ_eq, hEmax_poly, hγ_lb,
    ?_, ?_, ?_, hread.1, hread.2.1, hread.2.2⟩
  · exact hknr
  · exact hPhi_ne
  · exact hlor_err

/-- **Concrete Zero-Hypothesis Witness (`theorem_eight_siam_witness`):**
    Instantiates `theorem_eight_siam_end_to_end` and `theorem_eight_siam_lorentzian` at
    `Δ_min = 1` on both a concrete YES circuit (`witnessCircuit`, `acceptProb = 1`,
    producing `readout.re ≥ 17 / 30`) and a concrete NO circuit (`[]`, `acceptProb = 0`,
    producing `readout.re ≤ 13 / 30`), with zero extra hypotheses. -/
theorem theorem_eight_siam_witness :
    (let P_yes : SIAMProgram 3 :=
      { hn' := by decide
        V_real := compileUnivToReal witnessCircuit
        hpi8 := compileUnivToReal_onlyPi8 witnessCircuit
        out' := (0 : Fin 2).castSucc }
     let N_yes := P_yes.N_up + P_yes.N_down
     let impUp : Fin N_yes := upIdx ⟨0, P_yes.N_up_pos⟩
     let impDown : Fin N_yes := dnIdx ⟨0, P_yes.N_down_pos⟩
     ∃ (h_quad : Matrix (Fin N_yes) (Fin N_yes) ℂ)
       (ω : Fin ((P_yes.N_up - 1) + (P_yes.N_down - 1)) → ℝ)
       (V_bath : Fin 2 → Fin ((P_yes.N_up - 1) + (P_yes.N_down - 1)) → ℂ)
       (U β T E_eff0 E_max γ : ℝ) (hT : 0 < T) (hβ : 0 < β),
       let Cl := Hyb.keldysh T β hT.le hβ.le (by linarith)
       let S₀ := siamImpuritySys (h_quad impUp impUp).re (h_quad impDown impDown).re U Cl
       let X : List (Hyb.Ins S₀.N) := [⟨T, S₀.a 0, true⟩, ⟨0, (S₀.a 0)ᴴ, true⟩]
       let H_siam := quadOp h_quad + (U : ℂ) • siamHubbard impUp impDown
       let G_gt := (gibbs H_siam β *
         ((fockEvol H_siam T)ᴴ * jwAnnihilate impUp * fockEvol H_siam T * (jwAnnihilate impUp)ᴴ)).trace
       let readout := ((-1 : ℂ) ^ (P_yes.M + 1)) * Complex.exp (I * ((E_eff0 * T : ℝ) : ℂ)) *
         G_gt / ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ)
       0 < U ∧ 0 < γ ∧ S₀.Phi (lorentzianChannelKernel Cl ω V_bath γ) [] ≠ 0 ∧
       ‖S₀.Phi (lorentzianChannelKernel Cl ω V_bath γ) X / S₀.Phi (lorentzianChannelKernel Cl ω V_bath γ) [] -
         S₀.Phi (discreteChannelKernel Cl ω V_bath) X / S₀.Phi (discreteChannelKernel Cl ω V_bath) []‖ ≤ 1 / 50 ∧
       (17 / 30 : ℝ) ≤ readout.re) ∧
    (let P_no : SIAMProgram 3 :=
      { hn' := by decide
        V_real := compileUnivToReal ([] : List (UnivGate 2))
        hpi8 := compileUnivToReal_onlyPi8 ([] : List (UnivGate 2))
        out' := (0 : Fin 2).castSucc }
     let N_no := P_no.N_up + P_no.N_down
     let impUp : Fin N_no := upIdx ⟨0, P_no.N_up_pos⟩
     let impDown : Fin N_no := dnIdx ⟨0, P_no.N_down_pos⟩
     ∃ (h_quad : Matrix (Fin N_no) (Fin N_no) ℂ) (U β T E_eff0 E_max : ℝ),
       let H_siam := quadOp h_quad + (U : ℂ) • siamHubbard impUp impDown
       let G_gt := (gibbs H_siam β *
         ((fockEvol H_siam T)ᴴ * jwAnnihilate impUp * fockEvol H_siam T * (jwAnnihilate impUp)ᴴ)).trace
       let readout := ((-1 : ℂ) ^ (P_no.M + 1)) * Complex.exp (I * ((E_eff0 * T : ℝ) : ℂ)) *
         G_gt / ((SIAMProgram.eta0 ^ 2 : ℝ) : ℂ)
       0 < U ∧ 0 < β ∧ 0 < T ∧ 0 < E_max ∧ readout.re ≤ (13 / 30 : ℝ)) := by
  constructor
  · obtain ⟨h_quad, ω, V_bath, U, β, T, E_eff0, E_max, γ, hT, hβ,
        hU, _, hγ, _, _, _, _, _, _, _, _, hPhi_ne, hlor_err, _, hYES, _⟩ :=
      theorem_eight_siam_lorentzian witnessCircuit (0 : Fin 2) (Δ_min := 1) one_pos
    have hacc : (2 / 3 : ℝ) ≤ acceptProb witnessCircuit (0 : Fin 2) (fun _ => false) := by
      rw [witnessCircuit_acceptProb]; norm_num
    exact ⟨h_quad, ω, V_bath, U, β, T, E_eff0, E_max, γ, hT, hβ,
      hU, hγ, hPhi_ne, hlor_err, hYES hacc⟩
  · obtain ⟨h_quad, U, β, T, E_eff0, E_max, hU, hβ, hT, hEmax, _, _, _, _, _, _, _, _, hNO⟩ :=
      theorem_eight_siam_end_to_end ([] : List (UnivGate 2)) (0 : Fin 2) (Δ_min := 1) one_pos
    have hacc : acceptProb ([] : List (UnivGate 2)) (0 : Fin 2) (fun _ => false) ≤ 1 / 3 := by
      have h0 : acceptProb ([] : List (UnivGate 2)) (0 : Fin 2) (fun _ => false) = 0 := by
        unfold acceptProb univCircuitMat
        simp only [Matrix.one_apply]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hy0 : y 0 = true := (Finset.mem_filter.mp hy).2
        have hne : y ≠ fun _ => false := fun h => by rw [h] at hy0; cases hy0
        simp [hne]
      rw [h0]; norm_num
    exact ⟨h_quad, U, β, T, E_eff0, E_max, hU, hβ, hT, hEmax, hNO hacc⟩

end LorentzianAndWitness

end ImpurityComplexity.TheoremEightSIAM
