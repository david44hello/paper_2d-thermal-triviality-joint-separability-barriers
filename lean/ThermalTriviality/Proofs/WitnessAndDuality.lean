-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Variational
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 9.1–9.2 Core: Witness Insertion (Lemma 9.1), Remark 9.3, and Marginal-Constrained Free Entropy (Lemma 9.4)

* **Lemma 9.1 (`lem:bar-witness`):**
  (a) For `Q > 0`, `-Q ≤ W ≤ Q`, `T_± = Q ± W / 2`, `R_± = √T_±`, if `R = √Q` satisfies the ball
      bound with factor `c > 0` (`‖R O R⁻¹‖ ≤ c ‖O‖` and `‖R⁻¹ O R‖ ≤ c ‖O‖`), then `R_±`
      satisfies the ball bound with factor `√3 * c` (i.e., exponent shifted by `+ (1/2) log 3`).
  (b) `log Z(J_+) - log Z(J_-) = log((1 + x/2) / (1 - x/2))`, where `x = Tr(ρ W) ∈ [-1, 1]`.
  (c) If `log Z(J_+) - log Z(J_-) ≥ -ε` with `ε ≥ 0`, then `-Tr(ρ W) ≤ 2 tanh(ε / 2) ≤ ε`.
* **Remark 9.3 (`rem:bar-input`):** widening ratio-cell distance bound
  `(3/8 - 1/3) * b / (1 + 3/8) = b / 33 ≥ g / 44` when `b ≥ 3 g / 4`.
* **Lemma 9.4 (`lem:bar-constrained`):**
  Gibbs variational principle + finite-dimensional closed concave duality gives
  `P(J | μ) = inf_{Y_i} [log Z(J + ∑_i Y_i) + ∑_i Tr(Y_i μ_i)]` (attained by some state `θ`),
  and under Assumption 9.2 (`SeparateFieldComparison`),
  `P(H_A^+ | μ) ≥ P(H_A^- | μ) - δ₀`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality

/-- `U diag(d) U†`. -/
private noncomputable def ud {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) : Matrix n n ℂ :=
  U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ

section Interface

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral data of a Hermitian matrix in the form used below. -/
private lemma spec (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ A = ud U d ∧
      (∀ f : ℝ → ℝ, cfc f A = ud U (fun i => f (d i))) ∧
      vonNeumannEntropy A = ∑ i, Real.negMulLog (d i) := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), hA.eigenvalues, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  · exact Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  · intro f
    have h := hA.cfc_eq f
    rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply] at h
    exact h
  · unfold vonNeumannEntropy
    rw [dif_pos hA]

private lemma exp_ud {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (d : n → ℝ) :
    NormedSpace.exp (ud U d) = ud U (fun i => Real.exp (d i)) := by
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv h1
  have hu : IsUnit U := ⟨⟨U, Uᴴ, h1, h2⟩, rfl⟩
  have hd : NormedSpace.exp (fun i => ((d i : ℝ) : ℂ)) =
      fun i => ((Real.exp (d i) : ℝ) : ℂ) := by
    funext i
    refine (Pi.coe_exp (𝔸 := fun _ : n => ℂ) (fun i => ((d i : ℝ) : ℂ)) i).trans ?_
    rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  unfold ud
  rw [← hinv, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, hd]

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ opNorm X :=
  norm_nonneg X

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_conjTranspose (X : Matrix n n ℂ) : opNorm Xᴴ = opNorm X :=
  Matrix.l2_opNorm_conjTranspose X

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_eq_clm (X : Matrix n n ℂ) :
    opNorm X = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X‖ :=
  (Matrix.l2_opNorm_toEuclideanCLM X).symm

private lemma opNorm_le_iff_sum (X : Matrix n n ℂ) {k : ℝ} (hk : 0 ≤ k) :
    opNorm X ≤ k ↔ ∀ v : n → ℂ, ∑ i, ‖(X *ᵥ v) i‖ ^ 2 ≤ k ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have hT : ∀ v : EuclideanSpace ℂ n, ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X v‖ ^ 2 =
      ∑ i, ‖(X *ᵥ WithLp.ofLp v) i‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (congrFun (Matrix.ofLp_toEuclideanCLM X v) i)
  rw [opNorm_eq_clm]
  constructor
  · intro h
    have h0 : ∀ v : EuclideanSpace ℂ n,
        ∑ i, ‖(X *ᵥ WithLp.ofLp v) i‖ ^ 2 ≤ k ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
      intro v
      have h1 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X v‖ ≤ k * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right h (norm_nonneg v))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, hT, EuclideanSpace.norm_sq_eq] at h2
      exact h2
    exact fun v => h0 (WithLp.toLp 2 v)
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hk fun v => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg v))).mp ?_
    rw [mul_pow, hT, EuclideanSpace.norm_sq_eq]
    exact h (WithLp.ofLp v)

end Interface

section Aux

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma ud_mul {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) (a b : n → ℝ) :
    ud U a * ud U b = ud U (fun i => a i * b i) := by
  have h : ud U a * ud U b =
      U * (diagonal (fun i => ((a i : ℝ) : ℂ)) * ((Uᴴ * U) *
        diagonal (fun i => ((b i : ℝ) : ℂ)))) * Uᴴ := by
    simp only [ud, Matrix.mul_assoc]
  rw [h, h2, Matrix.one_mul, diagonal_mul_diagonal]
  simp only [ud, Complex.ofReal_mul]

private lemma ud_add (U : Matrix n n ℂ) (a b : n → ℝ) :
    ud U a + ud U b = ud U (fun i => a i + b i) := by
  simp only [ud, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, Complex.ofReal_add]

private lemma ud_smul (U : Matrix n n ℂ) (c : ℝ) (a : n → ℝ) :
    (c : ℂ) • ud U a = ud U (fun i => c * a i) := by
  have h : diagonal (fun i => ((c * a i : ℝ) : ℂ)) =
      (c : ℂ) • diagonal (fun i => ((a i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [ud, ud, h, Matrix.mul_smul, Matrix.smul_mul]

private lemma ud_neg (U : Matrix n n ℂ) (a : n → ℝ) :
    -ud U a = ud U (fun i => -a i) := by
  have h := ud_smul U (-1) a
  simpa using h

private lemma ud_const {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (c : ℝ) :
    ud U (fun _ => c) = (c : ℂ) • (1 : Matrix n n ℂ) := by
  have h : diagonal (fun _ : n => (c : ℂ)) = (c : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [ud, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]

private lemma ud_conjTranspose (U : Matrix n n ℂ) (a : n → ℝ) : (ud U a)ᴴ = ud U a := by
  have h : (diagonal (fun i => ((a i : ℝ) : ℂ)))ᴴ = diagonal (fun i => ((a i : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [ud, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h, Matrix.mul_assoc]

private lemma ud_trace {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) (a : n → ℝ) :
    (ud U a).trace = ((∑ i, a i : ℝ) : ℂ) := by
  rw [ud, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul, trace_diagonal,
    Complex.ofReal_sum]

private lemma star_mul_self_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h := Complex.conj_mul' z
  rw [Complex.ofReal_pow]
  exact h

private lemma ud_pair (U V : Matrix n n ℂ) (a b : n → ℝ) :
    (ud U a * ud V b).trace.re = ∑ i, ∑ j, ‖(Uᴴ * V) i j‖ ^ 2 * a i * b j := by
  have h : (ud U a * ud V b).trace =
      (diagonal (fun i => ((a i : ℝ) : ℂ)) * (Uᴴ * V) *
        (diagonal (fun i => ((b i : ℝ) : ℂ)) * (Uᴴ * V)ᴴ)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have : ud U a * ud V b = U * (diagonal (fun i => ((a i : ℝ) : ℂ)) * (Uᴴ * V) *
        (diagonal (fun i => ((b i : ℝ) : ℂ)) * Vᴴ)) := by
      simp only [ud, Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, diagonal_mul, conjTranspose_apply]
  have h3 := star_mul_self_c ((Uᴴ * V) i j)
  have h4 : ((a i : ℝ) : ℂ) * (Uᴴ * V) i j * (((b j : ℝ) : ℂ) * star ((Uᴴ * V) i j)) =
      ((‖(Uᴴ * V) i j‖ ^ 2 * a i * b j : ℝ) : ℂ) := by
    calc _ = (star ((Uᴴ * V) i j) * (Uᴴ * V) i j) * ((a i : ℝ) : ℂ) * ((b j : ℝ) : ℂ) := by ring
      _ = _ := by rw [h3, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [h4, Complex.ofReal_re]

private lemma row_sum {P : Matrix n n ℂ} (h : P * Pᴴ = 1) (i : n) : ∑ j, ‖P i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ((∑ j, ‖P i j‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, mul_comm, star_mul_self_c]
  exact Complex.ofReal_injective h2

private lemma col_sum {P : Matrix n n ℂ} (h : Pᴴ * P = 1) (j : n) : ∑ i, ‖P i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ((∑ i, ‖P i j‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, star_mul_self_c]
  exact Complex.ofReal_injective h2

private lemma trans_unitary {U V : Matrix n n ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hV1 : V * Vᴴ = 1) (hV2 : Vᴴ * V = 1) :
    (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 ∧ (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  constructor
  · calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV1, Matrix.mul_one, hU2]
  · calc Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU1, Matrix.mul_one, hV2]

private lemma ud_unconj {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) (d : n → ℝ) :
    Uᴴ * ud U d * U = diagonal (fun i => ((d i : ℝ) : ℂ)) := by
  calc Uᴴ * ud U d * U = (Uᴴ * U) * diagonal (fun i => ((d i : ℝ) : ℂ)) * (Uᴴ * U) := by
        simp only [ud, Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.one_mul, Matrix.mul_one]

private lemma mulVec_inj_of_left_inv {S R : Matrix n n ℂ} (h : S * R = 1) :
    Function.Injective R.mulVec := by
  intro x y hxy
  have h1 : S *ᵥ (R *ᵥ x) = S *ᵥ (R *ᵥ y) := congrArg (fun v => S *ᵥ v) hxy
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, Matrix.one_mulVec] at h1

private lemma ud_nonneg_of_psd {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) {d : n → ℝ}
    (h : (ud U d).PosSemidef) (i : n) : 0 ≤ d i := by
  have h3 := h.conjTranspose_mul_mul_same U
  rw [ud_unconj h2] at h3
  have h4 := h3.diag_nonneg (i := i)
  rw [diagonal_apply_eq] at h4
  exact Complex.zero_le_real.mp h4

private lemma ud_pos_of_pd {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) {d : n → ℝ}
    (h : (ud U d).PosDef) (i : n) : 0 < d i := by
  have h3 := h.conjTranspose_mul_mul_same (mulVec_inj_of_left_inv h2)
  rw [ud_unconj h2] at h3
  have h4 := h3.diag_pos (i := i)
  rw [diagonal_apply_eq] at h4
  exact Complex.zero_lt_real.mp h4

private lemma ud_psd (U : Matrix n n ℂ) {d : n → ℝ} (h : ∀ i, 0 ≤ d i) :
    (ud U d).PosSemidef := by
  have h1 : (diagonal (fun i => ((d i : ℝ) : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (h i)
  exact h1.mul_mul_conjTranspose_same U

private lemma ud_pd {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) {d : n → ℝ} (h : ∀ i, 0 < d i) :
    (ud U d).PosDef := by
  have h3 : (diagonal (fun i => ((d i : ℝ) : ℂ))).PosDef :=
    posDef_diagonal_iff.mpr fun i => Complex.zero_lt_real.mpr (h i)
  have h4 := h3.conjTranspose_mul_mul_same (B := Uᴴ) (mulVec_inj_of_left_inv h1)
  rwa [conjTranspose_conjTranspose] at h4

private lemma cfc_ud {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1)
    (d : n → ℝ) (f : ℝ → ℝ) : cfc f (ud U d) = ud U (fun i => f (d i)) := by
  obtain ⟨V, e, hV1, hV2, hA, hf, -⟩ := spec (ud U d) (ud_conjTranspose U d)
  rw [hf f]
  have hc : ∀ x : n → ℝ, Vᴴ * ud V x * U = diagonal (fun i => ((x i : ℝ) : ℂ)) * (Vᴴ * U) := by
    intro x
    calc Vᴴ * ud V x * U = (Vᴴ * V) * (diagonal (fun i => ((x i : ℝ) : ℂ)) * (Vᴴ * U)) := by
          simp only [ud, Matrix.mul_assoc]
      _ = _ := by rw [hV2, Matrix.one_mul]
  have hc' : ∀ x : n → ℝ, Vᴴ * ud U x * U = (Vᴴ * U) * diagonal (fun i => ((x i : ℝ) : ℂ)) := by
    intro x
    calc Vᴴ * ud U x * U = Vᴴ * U * diagonal (fun i => ((x i : ℝ) : ℂ)) * (Uᴴ * U) := by
          simp only [ud, Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.mul_one]
  have hE : diagonal (fun i => ((e i : ℝ) : ℂ)) * (Vᴴ * U) =
      (Vᴴ * U) * diagonal (fun i => ((d i : ℝ) : ℂ)) := by
    rw [← hc, ← hc', ← hA]
  have hF : diagonal (fun i => ((f (e i) : ℝ) : ℂ)) * (Vᴴ * U) =
      (Vᴴ * U) * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) := by
    ext i j
    have h := congrFun (congrFun hE i) j
    rw [diagonal_mul, mul_diagonal] at h
    rw [diagonal_mul, mul_diagonal]
    by_cases hz : (Vᴴ * U) i j = 0
    · rw [hz]; simp
    · have h5 : ((e i : ℝ) : ℂ) = ((d j : ℝ) : ℂ) :=
        mul_right_cancel₀ hz (h.trans (mul_comm _ _))
      have h6 : e i = d j := Complex.ofReal_injective h5
      rw [h6, mul_comm]
  have hG : Vᴴ * ud V (fun i => f (e i)) * U = Vᴴ * ud U (fun i => f (d i)) * U := by
    rw [hc, hc', hF]
  have hback : ∀ X : Matrix n n ℂ, V * (Vᴴ * X * U) * Uᴴ = X := by
    intro X
    calc V * (Vᴴ * X * U) * Uᴴ = (V * Vᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hV1, h1, Matrix.one_mul, Matrix.mul_one]
  rw [← hback (ud V fun i => f (e i)), hG, hback]

private lemma entropy_ud {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (d : n → ℝ) :
    vonNeumannEntropy (ud U d) = ∑ i, Real.negMulLog (d i) := by
  obtain ⟨V, e, hV1, hV2, hA, hf, hS⟩ := spec (ud U d) (ud_conjTranspose U d)
  have h3 := congrArg Matrix.trace ((hf Real.negMulLog).symm.trans (cfc_ud h1 h2 d Real.negMulLog))
  rw [ud_trace hV2, ud_trace h2] at h3
  rw [hS]
  exact Complex.ofReal_injective h3

/-! ### Traces of products of positive matrices -/

private lemma trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨U, a, hU1, hU2, hA', -, -⟩ := spec A hA.1
  obtain ⟨V, b, hV1, hV2, hB', -, -⟩ := spec B hB.1
  have ha : ∀ i, 0 ≤ a i := ud_nonneg_of_psd hU2 (hA' ▸ hA)
  have hb : ∀ i, 0 ≤ b i := ud_nonneg_of_psd hV2 (hB' ▸ hB)
  rw [hA', hB', ud_pair]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (ha i)) (hb j)

/-! ### Gibbs states -/

private lemma gibbsPartition_ud {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1)
    (E : n → ℝ) : gibbsPartition (ud U E) = ∑ i, Real.exp (-E i) := by
  rw [gibbsPartition, ud_neg, exp_ud h1 h2, ud_trace h2, Complex.ofReal_re]

private lemma gibbsState_ud {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1)
    (E : n → ℝ) : gibbsState (ud U E) =
      ud U (fun i => (gibbsPartition (ud U E))⁻¹ * Real.exp (-E i)) := by
  rw [gibbsState, ud_neg, exp_ud h1 h2, ud_smul]

private lemma gibbsPartition_pos [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    0 < gibbsPartition H := by
  obtain ⟨U, E, h1, h2, hA, -, -⟩ := spec H hH
  rw [hA, gibbsPartition_ud h1 h2]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

private lemma gibbsState_isState [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    IsState (gibbsState H) := by
  have hZ := gibbsPartition_pos hH
  obtain ⟨U, E, h1, h2, hA, -, -⟩ := spec H hH
  rw [hA] at hZ ⊢
  rw [gibbsState_ud h1 h2]
  refine ⟨ud_psd U fun i => mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le, ?_⟩
  rw [ud_trace h2, ← Finset.mul_sum, ← gibbsPartition_ud h1 h2, inv_mul_cancel₀ hZ.ne',
    Complex.ofReal_one]

private lemma xlog_ineq (a t : ℝ) (ha : 0 ≤ a) :
    Real.negMulLog a + a * t ≤ Real.exp t - a := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simp [Real.negMulLog, (Real.exp_pos t).le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos t) h)
    rw [Real.log_div (Real.exp_pos t).ne' h.ne', Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have h3 : a * (Real.exp t / a - 1) = Real.exp t - a := by
      field_simp
    rw [h3] at h2
    rw [Real.negMulLog]
    linarith

private lemma gibbs_ineq [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : IsState ρ) :
    vonNeumannEntropy ρ - (H * ρ).trace.re ≤ Real.log (gibbsPartition H) := by
  have hZ := gibbsPartition_pos hH
  obtain ⟨V, E, hV1, hV2, hA, -, -⟩ := spec H hH
  obtain ⟨U, l, hU1, hU2, hB, -, hS⟩ := spec ρ hρ.1.1
  have hl : ∀ i, 0 ≤ l i := ud_nonneg_of_psd hU2 (hB ▸ hρ.1)
  have hl1 : ∑ i, l i = 1 := by
    have h := hρ.2
    rw [hB, ud_trace hU2] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  obtain ⟨hP1, hP2⟩ := trans_unitary hV1 hV2 hU1 hU2
  have hrow := row_sum hP1
  have hcol := col_sum hP2
  have hZe : gibbsPartition H = ∑ i, Real.exp (-E i) := by rw [hA, gibbsPartition_ud hV1 hV2]
  have htr : (H * ρ).trace.re = ∑ j, ∑ i, ‖(Vᴴ * U) j i‖ ^ 2 * E j * l i := by
    rw [hA, hB, ud_pair]
  rw [hS, htr]
  generalize gibbsPartition H = Z at *
  generalize Vᴴ * U = P at *
  have hpt : ∀ j i, ‖P j i‖ ^ 2 * (Real.negMulLog (l i) + l i * (-E j - Real.log Z)) ≤
      ‖P j i‖ ^ 2 * (Z⁻¹ * Real.exp (-E j) - l i) := by
    intro j i
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h := xlog_ineq (l i) (-E j - Real.log Z) (hl i)
    have h2 : Real.exp (-E j - Real.log Z) = Z⁻¹ * Real.exp (-E j) := by
      rw [Real.exp_sub, Real.exp_log hZ, div_eq_inv_mul]
    rwa [h2] at h
  have hsum : ∑ j, ∑ i, ‖P j i‖ ^ 2 * (Real.negMulLog (l i) + l i * (-E j - Real.log Z)) ≤
      ∑ j, ∑ i, ‖P j i‖ ^ 2 * (Z⁻¹ * Real.exp (-E j) - l i) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hpt j i
  have hc : ∀ g : n → ℝ, ∑ j, ∑ i, ‖P j i‖ ^ 2 * g i = ∑ i, g i := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hcol i, one_mul]
  have hr : ∀ g : n → ℝ, ∑ j, ∑ i, ‖P j i‖ ^ 2 * g j = ∑ j, g j := by
    intro g
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hrow j, one_mul]
  have e1 : ∑ j, ∑ i, ‖P j i‖ ^ 2 * (Real.negMulLog (l i) + l i * (-E j - Real.log Z)) =
      (∑ j, ∑ i, ‖P j i‖ ^ 2 * Real.negMulLog (l i)) -
        (∑ j, ∑ i, ‖P j i‖ ^ 2 * E j * l i) -
        (∑ j, ∑ i, ‖P j i‖ ^ 2 * (l i * Real.log Z)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have e2 : ∑ j, ∑ i, ‖P j i‖ ^ 2 * (Z⁻¹ * Real.exp (-E j) - l i) =
      (∑ j, ∑ i, ‖P j i‖ ^ 2 * (Z⁻¹ * Real.exp (-E j))) - (∑ j, ∑ i, ‖P j i‖ ^ 2 * l i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e1, e2, hc (fun i => Real.negMulLog (l i)), hc (fun i => l i * Real.log Z), hc l,
    hr (fun j => Z⁻¹ * Real.exp (-E j)), ← Finset.sum_mul, ← Finset.mul_sum, hl1, ← hZe,
    inv_mul_cancel₀ hZ.ne', one_mul] at hsum
  linarith

private lemma gibbs_identity [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : IsState ρ) :
    vonNeumannEntropy ρ - (H * ρ).trace.re =
      Real.log (gibbsPartition H) - quantumRelativeEntropy ρ (gibbsState H) := by
  have hZ := gibbsPartition_pos hH
  obtain ⟨V, E, hV1, hV2, hA, -, -⟩ := spec H hH
  obtain ⟨U, l, hU1, hU2, hB, hf, hS⟩ := spec ρ hρ.1.1
  have hlogσ : cfc Real.log (gibbsState H) =
      -H - ((Real.log (gibbsPartition H) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    have h1 : gibbsState H = ud V (fun i => (gibbsPartition H)⁻¹ * Real.exp (-E i)) := by
      rw [hA, gibbsState_ud hV1 hV2]
    have h2 : (fun i => Real.log ((gibbsPartition H)⁻¹ * Real.exp (-E i))) =
        fun i => -E i + -Real.log (gibbsPartition H) := by
      funext i
      rw [Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      ring
    rw [h1, cfc_ud hV1 hV2, h2, ← ud_add, ← ud_neg, ← ud_neg, ud_const hV1, ← hA, sub_eq_add_neg]
  have hself : (ρ * cfc Real.log ρ).trace.re = -vonNeumannEntropy ρ := by
    have h1 : ρ * cfc Real.log ρ = ud U (fun i => l i * Real.log (l i)) := by
      rw [hf]
      conv_lhs => rw [hB]
      rw [ud_mul hU2]
    rw [h1, ud_trace hU2, Complex.ofReal_re, hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.negMulLog]
    ring
  have hcross : (ρ * cfc Real.log (gibbsState H)).trace.re =
      -(H * ρ).trace.re - Real.log (gibbsPartition H) := by
    rw [hlogσ, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_neg, Matrix.trace_smul, hρ.2, Matrix.trace_mul_comm ρ H]
    simp only [smul_eq_mul, mul_one, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  rw [quantumRelativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hself, hcross]
  ring

private lemma gibbs_attain [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    vonNeumannEntropy (gibbsState H) - (H * gibbsState H).trace.re =
      Real.log (gibbsPartition H) := by
  rw [gibbs_identity hH (gibbsState_isState hH), quantumRelativeEntropy, sub_self,
    Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, sub_zero]
/-- The entropy is the infimum of `Tr (H ρ) + log Z(H)` over Hermitian `H`. -/
private lemma entropy_approx [Nonempty n] {ρ : Matrix n n ℂ} (hρ : IsState ρ) {ε : ℝ}
    (hε : 0 < ε) : ∃ H : Matrix n n ℂ, H.IsHermitian ∧
      (H * ρ).trace.re + Real.log (gibbsPartition H) ≤ vonNeumannEntropy ρ + ε := by
  obtain ⟨U, l, hU1, hU2, hB, -, hS⟩ := spec ρ hρ.1.1
  have hl : ∀ i, 0 ≤ l i := ud_nonneg_of_psd hU2 (hB ▸ hρ.1)
  have hl1 : ∑ i, l i = 1 := by
    have h := hρ.2
    rw [hB, ud_trace hU2] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨δ, hδ, hNδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (Fintype.card n : ℝ) * δ = ε :=
    ⟨ε / Fintype.card n, div_pos hε hN, mul_div_cancel₀ ε hN.ne'⟩
  have hp : ∀ i, 0 < l i + δ := fun i => add_pos_of_nonneg_of_pos (hl i) hδ
  refine ⟨ud U (fun i => -Real.log (l i + δ)), ud_conjTranspose U _, ?_⟩
  have hZ : gibbsPartition (ud U (fun i => -Real.log (l i + δ))) = 1 + ε := by
    rw [gibbsPartition_ud hU1 hU2]
    calc ∑ i, Real.exp (- -Real.log (l i + δ)) = ∑ i, (l i + δ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [neg_neg, Real.exp_log (hp i)]
      _ = 1 + ε := by
          rw [Finset.sum_add_distrib, hl1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNδ]
  have hlogZ : Real.log (1 + ε) ≤ ε := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε by linarith)
    linarith
  have htr : (ud U (fun i => -Real.log (l i + δ)) * ρ).trace.re =
      ∑ i, -Real.log (l i + δ) * l i := by
    rw [hB, ud_mul hU2, ud_trace hU2, Complex.ofReal_re]
  have hle : ∑ i, -Real.log (l i + δ) * l i ≤ ∑ i, Real.negMulLog (l i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.negMulLog]
    rcases (hl i).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := Real.log_le_log h (show l i ≤ l i + δ by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      linarith
  rw [hZ, htr, hS]
  linarith

private lemma isState_combo {θ₁ θ₂ : Matrix n n ℂ} (h₁ : IsState θ₁) (h₂ : IsState θ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsState ((a : ℂ) • θ₁ + (b : ℂ) • θ₂) := by
  refine ⟨(h₁.1.smul (Complex.zero_le_real.mpr ha)).add
    (h₂.1.smul (Complex.zero_le_real.mpr hb)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.2, h₂.2, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

private lemma trace_combo (H θ₁ θ₂ : Matrix n n ℂ) (a b : ℝ) :
    (H * ((a : ℂ) • θ₁ + (b : ℂ) • θ₂)).trace.re =
      a * (H * θ₁).trace.re + b * (H * θ₂).trace.re := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

private lemma entropy_concave [Nonempty n] {θ₁ θ₂ : Matrix n n ℂ} (h₁ : IsState θ₁)
    (h₂ : IsState θ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * vonNeumannEntropy θ₁ + b * vonNeumannEntropy θ₂ ≤
      vonNeumannEntropy ((a : ℂ) • θ₁ + (b : ℂ) • θ₂) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨H, hH, hle⟩ := entropy_approx (isState_combo h₁ h₂ ha hb hab) hε
  rw [trace_combo] at hle
  have k1 := mul_le_mul_of_nonneg_left (gibbs_ineq hH h₁) ha
  have k2 := mul_le_mul_of_nonneg_left (gibbs_ineq hH h₂) hb
  have k3 : a * Real.log (gibbsPartition H) + b * Real.log (gibbsPartition H) =
      Real.log (gibbsPartition H) := by rw [← add_mul, hab, one_mul]
  rw [mul_sub] at k1 k2
  linarith

/-! ### Square roots -/

/-- Square root of a positive definite matrix together with its inverse. -/
private lemma sqrt_data {P : Matrix n n ℂ} (hP : P.PosDef) :
    ∃ S : Matrix n n ℂ, (psdSqrt P)ᴴ = psdSqrt P ∧ psdSqrt P * psdSqrt P = P ∧ Sᴴ = S ∧
      psdSqrt P * S = 1 ∧ S * psdSqrt P = 1 := by
  obtain ⟨U, d, h1, h2, hA, hf, -⟩ := spec P hP.1
  have hd : ∀ i, 0 < d i := ud_pos_of_pd h2 (hA ▸ hP)
  have hR : psdSqrt P = ud U (fun i => Real.sqrt (d i)) := hf Real.sqrt
  have hs : ∀ i, Real.sqrt (d i) ≠ 0 := fun i => (Real.sqrt_pos.mpr (hd i)).ne'
  refine ⟨ud U (fun i => (Real.sqrt (d i))⁻¹), ?_, ?_, ud_conjTranspose _ _, ?_, ?_⟩
  · rw [hR, ud_conjTranspose]
  · rw [hR, ud_mul h2]
    conv_rhs => rw [hA]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hd i).le
  · rw [hR, ud_mul h2]
    have : (fun i => Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) = fun _ => (1 : ℝ) := by
      funext i; exact mul_inv_cancel₀ (hs i)
    rw [this, ud_const h1, Complex.ofReal_one, one_smul]
  · rw [hR, ud_mul h2]
    have : (fun i => (Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hs i)
    rw [this, ud_const h1, Complex.ofReal_one, one_smul]

/-! ### The operator norm and the Loewner order -/

private lemma dot_self (v : n → ℂ) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, star_mul_self_c]

private lemma opNorm_le_iff (X : Matrix n n ℂ) {k : ℝ} (hk : 0 ≤ k) :
    opNorm X ≤ k ↔ (((k ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X).PosSemidef := by
  have key : ∀ v : n → ℂ,
      star v ⬝ᵥ ((((k ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X) *ᵥ v) =
        ((k ^ 2 * ∑ i, ‖v i‖ ^ 2 - ∑ i, ‖(X *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dot_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dot_self,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
  have hherm : (((k ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      conjTranspose_mul, conjTranspose_conjTranspose]
    congr 2
    exact Complex.conj_ofReal _
  rw [opNorm_le_iff_sum X hk]
  constructor
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v => ?_
    rw [key]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h v))
  · intro h v
    have h1 := h.dotProduct_mulVec_nonneg v
    rw [key] at h1
    exact sub_nonneg.mp (Complex.zero_le_real.mp h1)

private lemma conj_norm_iff {R S P : Matrix n n ℂ} (hR : Rᴴ = R) (hS : Sᴴ = S) (hRR : R * R = P)
    (hRS : R * S = 1) (hSR : S * R = 1) (O : Matrix n n ℂ) {k : ℝ} (hk : 0 ≤ k) :
    opNorm (R * O * S) ≤ k ↔ (((k ^ 2 : ℝ) : ℂ) • P - Oᴴ * P * O).PosSemidef := by
  have hX : (R * O * S)ᴴ * (R * O * S) = S * (Oᴴ * P * O) * S := by
    rw [conjTranspose_mul, conjTranspose_mul, hR, hS, ← hRR]
    simp only [Matrix.mul_assoc]
  rw [opNorm_le_iff _ hk, hX]
  constructor
  · intro h
    have h1 := h.conjTranspose_mul_mul_same R
    have h2 : Rᴴ * (((k ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - S * (Oᴴ * P * O) * S) * R =
        ((k ^ 2 : ℝ) : ℂ) • P - Oᴴ * P * O := by
      rw [hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hRR]
      congr 1
      calc R * (S * (Oᴴ * P * O) * S) * R = (R * S) * (Oᴴ * P * O) * (S * R) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hRS, hSR, Matrix.one_mul, Matrix.mul_one]
    rwa [h2] at h1
  · intro h
    have h1 := h.conjTranspose_mul_mul_same S
    have h2 : Sᴴ * (((k ^ 2 : ℝ) : ℂ) • P - Oᴴ * P * O) * S =
        ((k ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - S * (Oᴴ * P * O) * S := by
      rw [hS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 2
      calc S * P * S = (S * R) * (R * S) := by rw [← hRR]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRS, hSR, Matrix.one_mul]
    rwa [h2] at h1

private lemma half_smul_psd {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hc)

/-- `Q / 2 ≤ T_± ≤ 3 Q / 2`. -/
private lemma witnessT_bounds {Q W : Matrix n n ℂ}
    (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef) (sign : Bool) :
    (witnessT Q W sign - ((1 / 2 : ℝ) : ℂ) • Q).PosSemidef ∧
      (((3 / 2 : ℝ) : ℂ) • Q - witnessT Q W sign).PosSemidef := by
  have h1 := half_smul_psd hWQ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h2 := half_smul_psd hQW (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  cases sign
  · constructor
    · convert h1 using 1
      ext i j
      simp only [witnessT, Bool.false_eq_true, if_false, if_true, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    · convert h2 using 1
      ext i j
      simp only [witnessT, Bool.false_eq_true, if_false, if_true, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
  · constructor
    · convert h2 using 1
      ext i j
      simp only [witnessT, Bool.false_eq_true, if_false, if_true, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    · convert h1 using 1
      ext i j
      simp only [witnessT, Bool.false_eq_true, if_false, if_true, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring

private lemma witnessT_posDef {Q W : Matrix n n ℂ} (hQ : Q.PosDef)
    (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef) (sign : Bool) :
    (witnessT Q W sign).PosDef := by
  have h1 := (witnessT_bounds hWQ hQW sign).1
  have h2 : (((1 / 2 : ℝ) : ℂ) • Q).PosDef :=
    hQ.smul (Complex.zero_lt_real.mpr (by norm_num))
  have h3 := h2.add_posSemidef h1
  rwa [add_sub_cancel] at h3

private lemma witness_chain {Q T O : Matrix n n ℂ} {k : ℝ}
    (hT1 : (T - ((1 / 2 : ℝ) : ℂ) • Q).PosSemidef)
    (hT2 : (((3 / 2 : ℝ) : ℂ) • Q - T).PosSemidef)
    (h : (((k ^ 2 : ℝ) : ℂ) • Q - Oᴴ * Q * O).PosSemidef) :
    ((((Real.sqrt 3 * k) ^ 2 : ℝ) : ℂ) • T - Oᴴ * T * O).PosSemidef := by
  have h1 := half_smul_psd hT1 (show (0 : ℝ) ≤ 3 * k ^ 2 by positivity)
  have h2 := hT2.conjTranspose_mul_mul_same O
  have h3 := half_smul_psd h (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  have h4 := (h1.add h2).add h3
  have h5 : (Real.sqrt 3 * k) ^ 2 = 3 * k ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [h5]
  have h6 : ((3 * k ^ 2 : ℝ) : ℂ) • (T - ((1 / 2 : ℝ) : ℂ) • Q) +
      Oᴴ * (((3 / 2 : ℝ) : ℂ) • Q - T) * O +
      ((3 / 2 : ℝ) : ℂ) • (((k ^ 2 : ℝ) : ℂ) • Q - Oᴴ * Q * O) =
      ((3 * k ^ 2 : ℝ) : ℂ) • T - Oᴴ * T * O := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    generalize Oᴴ * Q * O = A
    generalize Oᴴ * T * O = B
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rwa [h6] at h4

private lemma witness_bound {Q W O : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hQ : Q.PosDef)
    (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef)
    (h : opNorm (psdSqrt Q * O * (psdSqrt Q)⁻¹) ≤ c * opNorm O) (sign : Bool) :
    opNorm (witnessR Q W sign * O * (witnessR Q W sign)⁻¹) ≤ Real.sqrt 3 * c * opNorm O := by
  have hk : 0 ≤ c * opNorm O := mul_nonneg hc.le (opNorm_nonneg O)
  obtain ⟨S, hR, hRR, hS, hRS, hSR⟩ := sqrt_data hQ
  obtain ⟨S', hR', hRR', hS', hRS', hSR'⟩ := sqrt_data (witnessT_posDef hQ hWQ hQW sign)
  rw [Matrix.inv_eq_right_inv hRS, conj_norm_iff hR hS hRR hRS hSR O hk] at h
  obtain ⟨hT1, hT2⟩ := witnessT_bounds hWQ hQW sign
  have h' := witness_chain hT1 hT2 h
  rw [witnessR, Matrix.inv_eq_right_inv hRS', mul_assoc (Real.sqrt 3) c,
    conj_norm_iff hR' hS' hRR' hRS' hSR' O (mul_nonneg (Real.sqrt_nonneg 3) hk)]
  exact h'

/-! ### Partition functions of the shifted Hamiltonians -/

private lemma gibbsPartition_witnessJ [Nonempty n] {H Q W : Matrix n n ℂ} (hH : H.IsHermitian)
    (hQ : Q.PosDef) (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef) (sign : Bool) :
    gibbsPartition (witnessJ H Q W sign) =
      gibbsPartition H * (gibbsState H * witnessT Q W sign).trace.re := by
  have hZ := gibbsPartition_pos hH
  have hexp : (NormedSpace.exp (-H)).PosDef := by
    obtain ⟨U, E, h1, h2, hA, -, -⟩ := spec H hH
    rw [hA, ud_neg, exp_ud h1 h2]
    exact ud_pd h1 fun i => Real.exp_pos _
  obtain ⟨S, hR, hRR, hS, hRS, hSR⟩ := sqrt_data (witnessT_posDef hQ hWQ hQW sign)
  have hM : (witnessR Q W sign * NormedSpace.exp (-H) * witnessR Q W sign).PosDef := by
    have h := hexp.conjTranspose_mul_mul_same (mulVec_inj_of_left_inv hSR)
    rwa [hR] at h
  have hJ : gibbsPartition (witnessJ H Q W sign) =
      (witnessR Q W sign * NormedSpace.exp (-H) * witnessR Q W sign).trace.re := by
    obtain ⟨V, m, h1, h2, hA, hf, -⟩ := spec _ hM.1
    have hm : ∀ i, 0 < m i := ud_pos_of_pd h2 (hA ▸ hM)
    rw [witnessJ, hf, ud_neg, gibbsPartition_ud h1 h2, hA, ud_trace h2, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_neg, Real.exp_log (hm i)]
  have htr : (witnessR Q W sign * NormedSpace.exp (-H) * witnessR Q W sign).trace =
      (NormedSpace.exp (-H) * witnessT Q W sign).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    congr 2
  have hg : (gibbsState H * witnessT Q W sign).trace.re =
      (gibbsPartition H)⁻¹ * (NormedSpace.exp (-H) * witnessT Q W sign).trace.re := by
    rw [gibbsState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hJ, htr, hg, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]

private lemma tanh_part {x ε : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hε : 0 ≤ ε)
    (h : -ε ≤ Real.log ((1 + x / 2) / (1 - x / 2))) :
    -x ≤ 2 * Real.tanh (ε / 2) ∧ 2 * Real.tanh (ε / 2) ≤ ε := by
  have hp : 0 < 1 + x / 2 := by linarith
  have hm : 0 < 1 - x / 2 := by linarith
  have ha := Real.exp_pos (ε / 2)
  have hb := Real.exp_pos (-(ε / 2))
  have hab : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hbb : Real.exp (-ε) = Real.exp (-(ε / 2)) * Real.exp (-(ε / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have haa : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-ε) * (1 - x / 2) ≤ 1 + x / 2 := by
    have h2 := Real.exp_le_exp.mpr h
    rw [Real.exp_log (div_pos hp hm)] at h2
    exact (le_div_iff₀ hm).mp h2
  have h3 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h4 := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr h3)
  rw [add_sub_cancel, Real.log_exp, div_le_iff₀ (by linarith)] at h4
  rw [Real.tanh_eq]
  rw [hbb] at h1
  rw [haa] at h4
  generalize Real.exp (ε / 2) = a at *
  generalize Real.exp (-(ε / 2)) = b at *
  have hs : 0 < a + b := add_pos ha hb
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hs]
    have h5 := mul_le_mul_of_nonneg_left h1 ha.le
    have h6 : a * (b * b * (1 - x / 2)) = b * (1 - x / 2) := by
      calc a * (b * b * (1 - x / 2)) = (a * b) * (b * (1 - x / 2)) := by ring
        _ = _ := by rw [hab, one_mul]
    rw [h6] at h5
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ hs]
    have h5 := mul_le_mul_of_nonneg_left h4 hb.le
    have h6 : b * (2 * (a * a - 1)) = 2 * (a - b) := by
      calc b * (2 * (a * a - 1)) = 2 * ((a * b) * a - b) := by ring
        _ = _ := by rw [hab, one_mul]
    have h7 : b * (ε * (a * a - 1 + 2)) = ε * (a + b) := by
      calc b * (ε * (a * a - 1 + 2)) = ε * ((a * b) * a + b) := by ring
        _ = _ := by rw [hab, one_mul]
    rw [h6, h7] at h5
    exact h5

end Aux

section Aux94

/-! ### Compactness of the set of states -/

section Compact

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_entry (i j : n) : Continuous fun θ : Matrix n n ℂ => θ i j :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_trace_mul (H : Matrix n n ℂ) :
    Continuous fun θ : Matrix n n ℂ => (H * θ).trace.re := by
  have h : (fun θ : Matrix n n ℂ => (H * θ).trace.re) =
      fun θ => (∑ i, ∑ j, H i j * θ j i).re := by
    funext θ
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  rw [h]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_entry j i))

private lemma isState_iff_real (θ : Matrix n n ℂ) :
    IsState θ ↔ (∀ i j, star (θ j i) = θ i j) ∧
      (∀ v : n → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * (θ i j * v j)).re) ∧ ∑ i, θ i i = 1 := by
  have hq : ∀ v : n → ℂ, star v ⬝ᵥ (θ *ᵥ v) = ∑ i, ∑ j, star (v i) * (θ i j * v j) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => h1.1.apply i j, fun v => ?_, h2⟩
    have h := h1.dotProduct_mulVec_nonneg v
    rw [hq] at h
    exact (Complex.le_def.mp h).1
  · rintro ⟨h1, h2, h3⟩
    have hh : θ.IsHermitian := Matrix.IsHermitian.ext h1
    refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh fun v => ?_, h3⟩
    rw [hq]
    refine Complex.le_def.mpr ⟨h2 v, ?_⟩
    have hs : star (∑ i, ∑ j, star (v i) * (θ i j * v j)) =
        ∑ i, ∑ j, star (v i) * (θ i j * v j) := by
      rw [star_sum, Finset.sum_comm]
      simp only [star_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', star_mul', star_star, h1]
      ring
    exact (Complex.conj_eq_iff_im.mp hs).symm

private lemma isClosed_states : IsClosed {θ : Matrix n n ℂ | IsState θ} := by
  have h : {θ : Matrix n n ℂ | IsState θ} =
      (⋂ i, ⋂ j, {θ : Matrix n n ℂ | star (θ j i) = θ i j}) ∩
      ((⋂ v : n → ℂ, {θ : Matrix n n ℂ | 0 ≤ (∑ i, ∑ j, star (v i) * (θ i j * v j)).re}) ∩
        {θ : Matrix n n ℂ | ∑ i, θ i i = 1}) := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact isState_iff_real θ
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (continuous_star.comp (continuous_entry j i)) (continuous_entry i j)) ?_
  refine IsClosed.inter (isClosed_iInter fun v => isClosed_le continuous_const ?_)
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_entry i i) continuous_const)
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_entry i j).mul continuous_const))

private lemma state_entry_le {θ : Matrix n n ℂ} (hθ : IsState θ) (i j : n) : ‖θ i j‖ ≤ 1 := by
  obtain ⟨U, l, h1, h2, hB, -, -⟩ := spec θ hθ.1.1
  have hl : ∀ k, 0 ≤ l k := ud_nonneg_of_psd h2 (hB ▸ hθ.1)
  have hl1 : ∑ k, l k = 1 := by
    have h := hθ.2
    rw [hB, ud_trace h2] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  have hU : ∀ a b, ‖U a b‖ ≤ 1 := by
    intro a b
    have h := row_sum h1 a
    have h3 : ‖U a b‖ ^ 2 ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun c => ‖U a c‖ ^ 2) (fun c _ => sq_nonneg _)
        (Finset.mem_univ b)
    nlinarith [norm_nonneg (U a b)]
  have he : θ i j = ∑ k, U i k * ((l k : ℝ) : ℂ) * star (U j k) := by
    conv_lhs => rw [hB]
    rw [ud, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
  rw [he, ← hl1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hl k)]
  have h3 : ‖U i k‖ * l k ≤ l k := by
    have := mul_le_mul_of_nonneg_right (hU i k) (hl k)
    linarith
  have h4 : 0 ≤ ‖U i k‖ * l k := mul_nonneg (norm_nonneg _) (hl k)
  have h5 := mul_le_mul_of_nonneg_left (hU j k) h4
  linarith

private lemma isCompact_states : IsCompact {θ : Matrix n n ℂ | IsState θ} := by
  have h : IsCompact (Set.pi Set.univ fun _ : n => Set.pi Set.univ fun _ : n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset h isClosed_states ?_
  intro θ hθ i _ j _
  rw [mem_closedBall_zero_iff]
  exact state_entry_le hθ i j

end Compact

/-! ### Partial traces and embeddings -/

private lemma traceToM_eq (G : VariationalGeometry) (i : Fin G.p) (θ : Matrix G.A G.A ℂ)
    (m m' : G.M i) :
    G.traceToM i θ m m' = ∑ r : G.A_rest, ∑ o : ∀ j : {j : Fin G.p // j ≠ i}, G.M j,
      θ (r, (Equiv.piSplitAt i G.M).symm (m, o)) (r, (Equiv.piSplitAt i G.M).symm (m', o)) :=
  rfl

private lemma embedM_eq (G : VariationalGeometry) (i : Fin G.p) (Y : Matrix (G.M i) (G.M i) ℂ)
    (r r' : G.A_rest) (m m' : G.M i) (o o' : ∀ j : {j : Fin G.p // j ≠ i}, G.M j) :
    G.embedM i Y (r, (Equiv.piSplitAt i G.M).symm (m, o))
      (r', (Equiv.piSplitAt i G.M).symm (m', o')) =
      if r = r' ∧ o = o' then Y m m' else 0 := by
  have h1 : ∀ (a : G.M i) (b : ∀ j : {j : Fin G.p // j ≠ i}, G.M j),
      (Equiv.piSplitAt i G.M).symm (a, b) i = a := by
    intro a b
    exact congrArg Prod.fst ((Equiv.piSplitAt i G.M).apply_symm_apply (a, b))
  have h2 : ∀ (a : G.M i) (b : ∀ j : {j : Fin G.p // j ≠ i}, G.M j) (j : Fin G.p) (hj : j ≠ i),
      (Equiv.piSplitAt i G.M).symm (a, b) j = b ⟨j, hj⟩ := by
    intro a b j hj
    exact congrFun (congrArg Prod.snd ((Equiv.piSplitAt i G.M).apply_symm_apply (a, b))) ⟨j, hj⟩
  have h3 : (∀ j : Fin G.p, j ≠ i → (Equiv.piSplitAt i G.M).symm (m, o) j =
      (Equiv.piSplitAt i G.M).symm (m', o') j) ↔ o = o' := by
    constructor
    · intro h
      funext ⟨j, hj⟩
      have := h j hj
      rwa [h2 m o j hj, h2 m' o' j hj] at this
    · intro h j hj
      rw [h2 m o j hj, h2 m' o' j hj, h]
  simp only [VariationalGeometry.embedM, h1, h3]

private lemma sum_A (G : VariationalGeometry) (i : Fin G.p) (F : G.A → ℂ) :
    ∑ x : G.A, F x = ∑ r : G.A_rest, ∑ m : G.M i,
      ∑ o : ∀ j : {j : Fin G.p // j ≠ i}, G.M j, F (r, (Equiv.piSplitAt i G.M).symm (m, o)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (Equiv.piSplitAt i G.M).symm, Fintype.sum_prod_type]
private lemma trace_embedM (G : VariationalGeometry) (i : Fin G.p)
    (Y : Matrix (G.M i) (G.M i) ℂ) (θ : Matrix G.A G.A ℂ) :
    (G.embedM i Y * θ).trace = (Y * G.traceToM i θ).trace := by
  have hL : (G.embedM i Y * θ).trace = ∑ r : G.A_rest, ∑ m : G.M i,
      ∑ o : ∀ j : {j : Fin G.p // j ≠ i}, G.M j, ∑ m' : G.M i,
        Y m m' * θ (r, (Equiv.piSplitAt i G.M).symm (m', o))
          (r, (Equiv.piSplitAt i G.M).symm (m, o)) := by
    rw [Matrix.trace, sum_A G i]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun o _ => ?_
    rw [diag_apply, Matrix.mul_apply, sum_A G i, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_eq_single o]
      · rw [embedM_eq, if_pos ⟨rfl, rfl⟩]
      · intro o' _ ho
        rw [embedM_eq, if_neg fun h => ho h.2.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr
      refine Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun o' _ => ?_
      rw [embedM_eq, if_neg fun h => hr h.1.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (Y * G.traceToM i θ).trace = ∑ m : G.M i, ∑ m' : G.M i, ∑ r : G.A_rest,
      ∑ o : ∀ j : {j : Fin G.p // j ≠ i}, G.M j,
        Y m m' * θ (r, (Equiv.piSplitAt i G.M).symm (m', o))
          (r, (Equiv.piSplitAt i G.M).symm (m, o)) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [traceToM_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
    (s' := fun _ => Finset.univ) (by simp)]
  conv_rhs =>
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]

private lemma embedM_isHermitian (G : VariationalGeometry) (i : Fin G.p)
    {Y : Matrix (G.M i) (G.M i) ℂ} (hY : Y.IsHermitian) : (G.embedM i Y).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp only [VariationalGeometry.embedM]
  by_cases h : x.1 = y.1 ∧ ∀ j : Fin G.p, j ≠ i → x.2 j = y.2 j
  · rw [if_pos h, if_pos ⟨h.1.symm, fun j hj => (h.2 j hj).symm⟩, hY.apply]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, fun j hj => (h'.2 j hj).symm⟩, star_zero]

private lemma field_isHermitian (G : VariationalGeometry) {J : Matrix G.A G.A ℂ}
    (hJ : J.IsHermitian) {Y : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ}
    (hY : ∀ i, (Y i).IsHermitian) :
    (J + ∑ i : Fin G.p, G.embedM i (Y i)).IsHermitian := by
  refine hJ.add ?_
  rw [Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => embedM_isHermitian G i (hY i)

private lemma trace_field (G : VariationalGeometry) (J θ : Matrix G.A G.A ℂ)
    (Y : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ) :
    ((J + ∑ i : Fin G.p, G.embedM i (Y i)) * θ).trace.re =
      (J * θ).trace.re + ∑ i : Fin G.p, (Y i * G.traceToM i θ).trace.re := by
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Finset.sum_mul, Matrix.trace_sum,
    Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [trace_embedM]

private lemma traceToM_isHermitian (G : VariationalGeometry) (i : Fin G.p)
    {θ : Matrix G.A G.A ℂ} (hθ : θ.IsHermitian) : (G.traceToM i θ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun m m' => ?_
  simp only [traceToM_eq, star_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun o _ => hθ.apply _ _

private lemma traceToM_combo (G : VariationalGeometry) (i : Fin G.p)
    (θ₁ θ₂ : Matrix G.A G.A ℂ) (a b : ℂ) (m m' : G.M i) :
    G.traceToM i (a • θ₁ + b • θ₂) m m' =
      a * G.traceToM i θ₁ m m' + b * G.traceToM i θ₂ m m' := by
  simp only [traceToM_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

private lemma continuous_traceToM (G : VariationalGeometry) (i : Fin G.p) (m m' : G.M i) :
    Continuous fun θ : Matrix G.A G.A ℂ => G.traceToM i θ m m' := by
  simp only [traceToM_eq]
  exact continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun o _ => continuous_entry _ _

/-! ### Weak duality -/

private lemma weak_duality (G : VariationalGeometry) {J : Matrix G.A G.A ℂ}
    (hJ : J.IsHermitian) {μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ}
    {θ : Matrix G.A G.A ℂ} (hθ : IsState θ) (hμ : ∀ i, G.traceToM i θ = μ i)
    {Y : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ} (hY : ∀ i, (Y i).IsHermitian) :
    vonNeumannEntropy θ - (J * θ).trace.re ≤
      Real.log (gibbsPartition (J + ∑ i : Fin G.p, G.embedM i (Y i))) +
        ∑ i : Fin G.p, (Y i * μ i).trace.re := by
  have h := gibbs_ineq (field_isHermitian G hJ hY) hθ
  rw [trace_field] at h
  simp only [hμ] at h
  linarith

private lemma free_bddAbove (G : VariationalGeometry) {J : Matrix G.A G.A ℂ}
    (hJ : J.IsHermitian) (μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ) :
    BddAbove {r : ℝ | ∃ θ : Matrix G.A G.A ℂ,
      IsState θ ∧ (∀ i : Fin G.p, G.traceToM i θ = μ i) ∧
      r = vonNeumannEntropy θ - (J * θ).trace.re} := by
  refine ⟨Real.log (gibbsPartition J), ?_⟩
  rintro r ⟨θ, hθ, -, rfl⟩
  exact gibbs_ineq hJ hθ

private lemma free_le_dual (G : VariationalGeometry) {J : Matrix G.A G.A ℂ}
    (hJ : J.IsHermitian) {μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ}
    (hfeas : ∃ θ₀ : Matrix G.A G.A ℂ, IsState θ₀ ∧ ∀ i, G.traceToM i θ₀ = μ i)
    {Y : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ} (hY : ∀ i, (Y i).IsHermitian) :
    constrainedFreeEntropy G J μ ≤
      Real.log (gibbsPartition (J + ∑ i : Fin G.p, G.embedM i (Y i))) +
        ∑ i : Fin G.p, (Y i * μ i).trace.re := by
  obtain ⟨θ₀, h0, h0'⟩ := hfeas
  refine csSup_le ⟨_, θ₀, h0, h0', rfl⟩ ?_
  rintro r ⟨θ, hθ, hμ, rfl⟩
  exact weak_duality G hJ hθ hμ hY

/-! ### The hypograph -/

private abbrev MargSpace (G : VariationalGeometry) : Type :=
  (∀ i : Fin G.p, G.M i → G.M i → ℂ) × ℝ

/-- Pairs `(ν, t)` with `t ≤ S(θ) - Tr (J θ)` for some state `θ` with marginals `ν`. -/
private def hypo (G : VariationalGeometry) (J : Matrix G.A G.A ℂ) : Set (MargSpace G) :=
  {q | ∃ θ : Matrix G.A G.A ℂ, IsState θ ∧ (∀ i m m', G.traceToM i θ m m' = q.1 i m m') ∧
    q.2 ≤ vonNeumannEntropy θ - (J * θ).trace.re}

private lemma hypo_convex (G : VariationalGeometry) (J : Matrix G.A G.A ℂ) :
    Convex ℝ (hypo G J) := by
  rintro q₁ ⟨θ₁, h₁, hm₁, ht₁⟩ q₂ ⟨θ₂, h₂, hm₂, ht₂⟩ a b ha hb hab
  refine ⟨(a : ℂ) • θ₁ + (b : ℂ) • θ₂, isState_combo h₁ h₂ ha hb hab, ?_, ?_⟩
  · intro i m m'
    rw [traceToM_combo, hm₁, hm₂, ← Complex.real_smul, ← Complex.real_smul]
    rfl
  · have h3 := entropy_concave h₁ h₂ ha hb hab
    rw [trace_combo]
    have k1 := mul_le_mul_of_nonneg_left ht₁ ha
    have k2 := mul_le_mul_of_nonneg_left ht₂ hb
    have k3 : (a • q₁ + b • q₂).2 = a * q₁.2 + b * q₂.2 := by simp
    rw [k3]
    rw [mul_sub] at k1 k2
    linarith

private lemma hypo_isClosed (G : VariationalGeometry) (J : Matrix G.A G.A ℂ) :
    IsClosed (hypo G J) := by
  haveI : CompactSpace {θ : Matrix G.A G.A ℂ | IsState θ} :=
    isCompact_iff_compactSpace.mp isCompact_states
  let C : Set ({θ : Matrix G.A G.A ℂ | IsState θ} × MargSpace G) :=
    (⋂ i, ⋂ m, ⋂ m', {q | G.traceToM i q.1.1 m m' = q.2.1 i m m'}) ∩
      ⋂ H : {H : Matrix G.A G.A ℂ // H.IsHermitian},
        {q | q.2.2 + (J * q.1.1).trace.re ≤
          (H.1 * q.1.1).trace.re + Real.log (gibbsPartition H.1)}
  have c1 : Continuous fun q : {θ : Matrix G.A G.A ℂ | IsState θ} × MargSpace G => q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hC : IsClosed C := by
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun m =>
      isClosed_iInter fun m' => isClosed_eq ((continuous_traceToM G i m m').comp c1) ?_)
      (isClosed_iInter fun H => isClosed_le ?_ ?_)
    · exact (continuous_apply m').comp ((continuous_apply m).comp ((continuous_apply i).comp
        (continuous_fst.comp continuous_snd)))
    · exact (continuous_snd.comp continuous_snd).add ((continuous_trace_mul J).comp c1)
    · exact ((continuous_trace_mul H.1).comp c1).add continuous_const
  have h : hypo G J = Prod.snd '' C := by
    ext q
    constructor
    · rintro ⟨θ, hθ, hm, ht⟩
      refine ⟨(⟨θ, hθ⟩, q), ⟨?_, ?_⟩, rfl⟩
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact hm
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro H
        have h1 := gibbs_ineq H.2 hθ
        linarith
    · rintro ⟨⟨⟨θ, hθ⟩, q'⟩, ⟨h1, h2⟩, rfl⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h1 h2
      refine ⟨θ, hθ, h1, ?_⟩
      have h3 : q'.2 + (J * θ).trace.re ≤ vonNeumannEntropy θ := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨H, hH, hle⟩ := entropy_approx hθ hε
        exact (h2 ⟨H, hH⟩).trans hle
      show q'.2 ≤ _
      linarith
  rw [h]
  exact isClosedMap_snd_of_compactSpace C hC

private lemma free_attained (G : VariationalGeometry) {J : Matrix G.A G.A ℂ}
    (hJ : J.IsHermitian) {μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ}
    (hfeas : ∃ θ₀ : Matrix G.A G.A ℂ, IsState θ₀ ∧ ∀ i, G.traceToM i θ₀ = μ i) :
    ∃ θ : Matrix G.A G.A ℂ, IsState θ ∧ (∀ i, G.traceToM i θ = μ i) ∧
      vonNeumannEntropy θ - (J * θ).trace.re = constrainedFreeEntropy G J μ := by
  obtain ⟨θ₀, h0, h0'⟩ := hfeas
  have hmem := csSup_mem_closure (s := {r : ℝ | ∃ θ : Matrix G.A G.A ℂ,
      IsState θ ∧ (∀ i : Fin G.p, G.traceToM i θ = μ i) ∧
      r = vonNeumannEntropy θ - (J * θ).trace.re}) ⟨_, θ₀, h0, h0', rfl⟩ (free_bddAbove G hJ μ)
  have hcl : IsClosed {t : ℝ | ((fun i m m' => μ i m m', t) : MargSpace G) ∈ hypo G J} :=
    (hypo_isClosed G J).preimage (continuous_const.prodMk continuous_id)
  have hsub : {r : ℝ | ∃ θ : Matrix G.A G.A ℂ,
      IsState θ ∧ (∀ i : Fin G.p, G.traceToM i θ = μ i) ∧
      r = vonNeumannEntropy θ - (J * θ).trace.re} ⊆
      {t : ℝ | ((fun i m m' => μ i m m', t) : MargSpace G) ∈ hypo G J} := by
    rintro r ⟨θ, hθ, hm, rfl⟩
    exact ⟨θ, hθ, fun i m m' => by rw [hm i], le_rfl⟩
  obtain ⟨θ, hθ, hm, ht⟩ := closure_minimal hsub hcl hmem
  have hm' : ∀ i, G.traceToM i θ = μ i := fun i => by ext m m'; exact hm i m m'
  exact ⟨θ, hθ, hm', le_antisymm (le_csSup (free_bddAbove G hJ μ) ⟨θ, hθ, hm', rfl⟩) ht⟩

/-! ### Real linear functionals on matrices -/

private lemma functional_repr {m : Type*} [Fintype m] [DecidableEq m]
    (g : (m → m → ℂ) →ₗ[ℝ] ℝ) :
    ∃ Y : Matrix m m ℂ, Y.IsHermitian ∧
      ∀ ν : m → m → ℂ, (∀ a b, star (ν b a) = ν a b) →
        g ν = (Y * (Matrix.of ν)).trace.re := by
  let e : m → m → ℂ → (m → m → ℂ) := fun a b z x y => if x = a ∧ y = b then z else 0
  let Y₀ : Matrix m m ℂ := fun b a =>
    ((g (e a b 1) : ℝ) : ℂ) - ((g (e a b Complex.I) : ℝ) : ℂ) * Complex.I
  have hdec : ∀ ν : m → m → ℂ, ν = ∑ a, ∑ b,
      ((ν a b).re • e a b 1 + (ν a b).im • e a b Complex.I) := by
    intro ν
    funext x y
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, e]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, Complex.real_smul, Complex.real_smul, mul_one,
        Complex.re_add_im]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hg : ∀ ν : m → m → ℂ, g ν = (Y₀ * (Matrix.of ν)).trace.re := by
    intro ν
    have h1 : g ν = ∑ a, ∑ b, ((ν a b).re * g (e a b 1) + (ν a b).im * g (e a b Complex.I)) := by
      conv_lhs => rw [hdec ν]
      simp only [map_sum, map_add, map_smul, smul_eq_mul]
    rw [h1, Matrix.trace, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Y₀, Matrix.of_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine ⟨((1 / 2 : ℝ) : ℂ) • (Y₀ + Y₀ᴴ), ?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      add_comm]
    congr 1
    exact Complex.conj_ofReal _
  · intro ν hν
    have hνh : (Matrix.of ν)ᴴ = Matrix.of ν := by
      ext a b
      rw [conjTranspose_apply]
      exact hν a b
    have h2 : (Y₀ᴴ * Matrix.of ν).trace.re = (Y₀ * Matrix.of ν).trace.re := by
      have h3 : Y₀ᴴ * Matrix.of ν = (Matrix.of ν * Y₀)ᴴ := by rw [conjTranspose_mul, hνh]
      rw [h3, trace_conjTranspose, Matrix.trace_mul_comm]
      exact Complex.conj_re _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.add_mul,
      Matrix.trace_add, Complex.add_re, h2, hg]
    ring

/-! ### Strong duality -/

private lemma strong_duality (G : VariationalGeometry) {J : Matrix G.A G.A ℂ}
    (hJ : J.IsHermitian) {μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ}
    (hfeas : ∃ θ₀ : Matrix G.A G.A ℂ, IsState θ₀ ∧ ∀ i, G.traceToM i θ₀ = μ i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ, (∀ i, (Y i).IsHermitian) ∧
      Real.log (gibbsPartition (J + ∑ i : Fin G.p, G.embedM i (Y i))) +
        ∑ i : Fin G.p, (Y i * μ i).trace.re ≤ constrainedFreeEntropy G J μ + ε := by
  obtain ⟨θ, hθ, hm, hP⟩ := free_attained G hJ hfeas
  let ν₀ : ∀ i : Fin G.p, G.M i → G.M i → ℂ := fun i m m' => μ i m m'
  have hin : ((ν₀, constrainedFreeEntropy G J μ) : MargSpace G) ∈ hypo G J :=
    ⟨θ, hθ, fun i m m' => by rw [hm i], hP.ge⟩
  have hout : ((ν₀, constrainedFreeEntropy G J μ + ε) : MargSpace G) ∉ hypo G J := by
    rintro ⟨θ', hθ', hm', ht'⟩
    have h1 : ∀ i, G.traceToM i θ' = μ i := fun i => by ext m m'; exact hm' i m m'
    have h2 : vonNeumannEntropy θ' - (J * θ').trace.re ≤ constrainedFreeEntropy G J μ :=
      le_csSup (free_bddAbove G hJ μ) ⟨θ', hθ', h1, rfl⟩
    have h3 : constrainedFreeEntropy G J μ + ε ≤ vonNeumannEntropy θ' - (J * θ').trace.re := ht'
    linarith
  obtain ⟨f, u, hfu, huf⟩ :=
    geometric_hahn_banach_closed_point (hypo_convex G J) (hypo_isClosed G J) hout
  let F : MargSpace G →ₗ[ℝ] ℝ := ↑f
  have hFf : ∀ q, F q = f q := fun _ => rfl
  let L : (∀ i : Fin G.p, G.M i → G.M i → ℂ) →ₗ[ℝ] ℝ := F ∘ₗ LinearMap.inl ℝ _ ℝ
  have hsplit : ∀ (ν : ∀ i : Fin G.p, G.M i → G.M i → ℂ) (t : ℝ),
      f (ν, t) = L ν + t * f (0, 1) := by
    intro ν t
    have h1 : ((ν, t) : MargSpace G) = (ν, 0) + t • ((0, 1) : MargSpace G) := by
      ext <;> simp
    have h2 : L ν = F (ν, 0) := rfl
    rw [h2, hFf, h1, map_add, map_smul, smul_eq_mul]
  have hα : 0 < f (0, 1) := by
    have h1 := (hfu _ hin).trans huf
    rw [hsplit ν₀ (constrainedFreeEntropy G J μ),
      hsplit ν₀ (constrainedFreeEntropy G J μ + ε)] at h1
    have h2 : 0 < ε * f (0, 1) := by linarith
    exact pos_of_mul_pos_right h2 hε.le
  generalize hα' : f (0, 1) = α at hsplit hα
  have hrep : ∀ i : Fin G.p, ∃ Y : Matrix (G.M i) (G.M i) ℂ, Y.IsHermitian ∧
      ∀ ν : G.M i → G.M i → ℂ, (∀ a b, star (ν b a) = ν a b) →
        (L ∘ₗ LinearMap.single ℝ (fun i : Fin G.p => G.M i → G.M i → ℂ) i) ν =
          (Y * (Matrix.of ν)).trace.re := fun i => functional_repr _
  choose Y hYh hY using hrep
  have hLsum : ∀ (θ' : Matrix G.A G.A ℂ), θ'.IsHermitian →
      L (fun i m m' => G.traceToM i θ' m m') =
        ∑ i : Fin G.p, (Y i * G.traceToM i θ').trace.re := by
    intro θ' hθ'
    have h1 : (fun i m m' => G.traceToM i θ' m m' : ∀ i : Fin G.p, G.M i → G.M i → ℂ) =
        ∑ i : Fin G.p, Pi.single i (fun m m' => G.traceToM i θ' m m') :=
      (Finset.univ_sum_single _).symm
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hY i _ fun a b => (traceToM_isHermitian G i hθ').apply a b
  let Y' : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ := fun i => ((-α⁻¹ : ℝ) : ℂ) • Y i
  have hY'h : ∀ i, (Y' i).IsHermitian := by
    intro i
    show (((-α⁻¹ : ℝ) : ℂ) • Y i)ᴴ = ((-α⁻¹ : ℝ) : ℂ) • Y i
    rw [conjTranspose_smul, (hYh i).eq]
    congr 1
    exact Complex.conj_ofReal _
  have hY'tr : ∀ θ' : Matrix G.A G.A ℂ, θ'.IsHermitian →
      ∑ i : Fin G.p, (Y' i * G.traceToM i θ').trace.re =
        -α⁻¹ * L (fun i m m' => G.traceToM i θ' m m') := by
    intro θ' hθ'
    rw [hLsum θ' hθ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (((-α⁻¹ : ℝ) : ℂ) • Y i * G.traceToM i θ').trace.re = _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  refine ⟨Y', hY'h, ?_⟩
  have hH := field_isHermitian G hJ hY'h
  have hσ := gibbsState_isState hH
  have hat := gibbs_attain hH
  generalize hHdef : J + ∑ i : Fin G.p, G.embedM i (Y' i) = H' at *
  generalize gibbsState H' = σ at hσ hat
  have hσin : (((fun i m m' => G.traceToM i σ m m'),
      vonNeumannEntropy σ - (J * σ).trace.re) : MargSpace G) ∈ hypo G J :=
    ⟨σ, hσ, fun _ _ _ => rfl, le_rfl⟩
  have hlt := (hfu _ hσin).trans huf
  rw [hsplit, hsplit] at hlt
  have hμL : L ν₀ = L (fun i m m' => G.traceToM i θ m m') := by
    congr 1
    funext i m m'
    rw [hm i]
  have h1 := hY'tr σ hσ.1.1
  have h2 := hY'tr θ hθ.1.1
  simp only [hm] at h2
  have h3 : (H' * σ).trace.re = (J * σ).trace.re +
      ∑ i : Fin G.p, (Y' i * G.traceToM i σ).trace.re := by
    rw [← hHdef, trace_field]
  rw [h1] at h3
  rw [← hat, h3, h2]
  rw [hμL] at hlt
  simp only [hm] at hlt
  generalize L (fun i m m' => G.traceToM i σ m m') = A at *
  generalize L (fun i m m' => μ i m m') = B at *
  have h4 := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hα)
  have h5 : ∀ x y : ℝ, α⁻¹ * (x + y * α) = α⁻¹ * x + y := by
    intro x y
    field_simp
  rw [h5, h5] at h4
  linarith

end Aux94

section Lemma91

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Lemma 9.1(a): if `Q > 0`, `-Q ≤ W ≤ Q`, and `R = √Q` satisfies the ball bound with factor
`c > 0` on `O` and `O†`, then `R_± = √(Q ± W / 2)` satisfies the ball bound with factor `√3 * c`
(equivalently, `exp(C + (1/2) log 3)` when `c = exp C`). -/
theorem lem_9_1_a_proof (Q W O : Matrix n n ℂ) (c : ℝ)
    (hQ : Q.PosDef) (hW : W.IsHermitian)
    (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef)
    (hc : 0 < c)
    (hballO : SatisfiesBallFactor (psdSqrt Q) c O)
    (hballOd : SatisfiesBallFactor (psdSqrt Q) c Oᴴ)
    (sign : Bool) :
    SatisfiesBallFactor (witnessR Q W sign) (Real.sqrt 3 * c) O := by
  have hOd : opNorm Oᴴ = opNorm O := opNorm_conjTranspose O
  refine ⟨witness_bound hc hQ hWQ hQW hballO.1 sign, ?_⟩
  obtain ⟨S, hR, hRR, hS, hRS, hSR⟩ := sqrt_data (witnessT_posDef hQ hWQ hQW sign)
  have h := witness_bound hc hQ hWQ hQW hballOd.1 sign
  rw [witnessR, Matrix.inv_eq_right_inv hRS] at h ⊢
  have hadj : (S * O * psdSqrt (witnessT Q W sign))ᴴ =
      psdSqrt (witnessT Q W sign) * Oᴴ * S := by
    rw [conjTranspose_mul, conjTranspose_mul, hR, hS, Matrix.mul_assoc]
  rw [← opNorm_conjTranspose, hadj, ← hOd]
  exact h

/-- Lemma 9.1(b) & (c): for Hermitian `H`, `Q > 0` with `Tr(ρ Q) = 1` (`ρ = e^{-H} / Z(H)`),
Hermitian `W` with `-Q ≤ W ≤ Q`, and `x = Tr(ρ W)`:
* `x ∈ [-1, 1]`,
* `log Z(J_+) - log Z(J_-) = log ((1 + x / 2) / (1 - x / 2))`,
* if `log Z(J_+) - log Z(J_-) ≥ -ε` with `ε ≥ 0`, then `-x ≤ 2 * Real.tanh (ε / 2) ≤ ε`. -/
theorem lem_9_1_bc_proof [Nonempty n] (H Q W : Matrix n n ℂ)
    (hH : H.IsHermitian) (hQ : Q.PosDef) (hW : W.IsHermitian)
    (hWQ : (Q - W).PosSemidef) (hQW : (W + Q).PosSemidef)
    (hnorm : (gibbsState H * Q).trace.re = 1) :
    let x := (gibbsState H * W).trace.re
    (-1 ≤ x ∧ x ≤ 1) ∧
    Real.log (gibbsPartition (witnessJ H Q W true)) -
      Real.log (gibbsPartition (witnessJ H Q W false)) =
      Real.log ((1 + x / 2) / (1 - x / 2)) ∧
    ∀ ε : ℝ, 0 ≤ ε →
      -ε ≤ Real.log (gibbsPartition (witnessJ H Q W true)) -
        Real.log (gibbsPartition (witnessJ H Q W false)) →
      -x ≤ 2 * Real.tanh (ε / 2) ∧ 2 * Real.tanh (ε / 2) ≤ ε := by
  intro x
  have hZ := gibbsPartition_pos hH
  have hρ := (gibbsState_isState hH).1
  have h1 : (gibbsState H * (Q - W)).trace.re = 1 - x := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hnorm]
  have h2 : (gibbsState H * (W + Q)).trace.re = x + 1 := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, hnorm]
  have h3 := trace_mul_nonneg hρ hWQ
  have h4 := trace_mul_nonneg hρ hQW
  rw [h1] at h3
  rw [h2] at h4
  have hx1 : -1 ≤ x := by linarith
  have hx2 : x ≤ 1 := by linarith
  have hhalf : (gibbsState H * ((1 / 2 : ℂ) • W)).trace.re = x / 2 := by
    have h5 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [h5, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    show 1 / 2 * x = x / 2
    ring
  have hTp : (gibbsState H * witnessT Q W true).trace.re = 1 + x / 2 := by
    show (gibbsState H * (Q + (1 / 2 : ℂ) • W)).trace.re = _
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, hnorm, hhalf]
  have hTm : (gibbsState H * witnessT Q W false).trace.re = 1 - x / 2 := by
    show (gibbsState H * (Q - (1 / 2 : ℂ) • W)).trace.re = _
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hnorm, hhalf]
  have hp : 0 < 1 + x / 2 := by linarith
  have hm : 0 < 1 - x / 2 := by linarith
  have hlog : Real.log (gibbsPartition (witnessJ H Q W true)) -
      Real.log (gibbsPartition (witnessJ H Q W false)) =
      Real.log ((1 + x / 2) / (1 - x / 2)) := by
    rw [gibbsPartition_witnessJ hH hQ hWQ hQW true, gibbsPartition_witnessJ hH hQ hWQ hQW false,
      hTp, hTm, Real.log_mul hZ.ne' hp.ne', Real.log_mul hZ.ne' hm.ne',
      Real.log_div hp.ne' hm.ne']
    ring
  refine ⟨⟨hx1, hx2⟩, hlog, fun ε hε h => ?_⟩
  rw [hlog] at h
  exact tanh_part hx1 hx2 hε h

/-- Remark 9.3 ratio-cell geometric distance bound:
if `d_i(x) ≤ (1/3) b_i(x)` and `d_i(y) ≥ (3/8) b_i(y)` with triangle inequality
`|b_i(x) - b_i(y)| ≤ dist(x, y)` and `d_i(y) ≤ d_i(x) + dist(x, y)`, then
`dist(x, y) ≥ b_i(x) / 33`; and if additionally `b_i(x) ≥ 3 g / 4`, then `dist(x, y) ≥ g / 44`. -/
theorem rem_9_3_ratio_dist_proof (di_x bi_x di_y bi_y dist_xy g : ℝ)
    (hU : di_x ≤ (1 / 3 : ℝ) * bi_x)
    (hExt : (3 / 8 : ℝ) * bi_y ≤ di_y)
    (htri_b : bi_x - dist_xy ≤ bi_y)
    (htri_d : di_y ≤ di_x + dist_xy) :
    bi_x / 33 ≤ dist_xy ∧ ((3 / 4 : ℝ) * g ≤ bi_x → g / 44 ≤ dist_xy) := by
  have h : bi_x / 33 ≤ dist_xy := by linarith
  exact ⟨h, fun hg => by linarith⟩

end Lemma91

section Lemma94

/-- Gibbs variational principle (finite-dimensional): for every Hermitian `H` and density matrix `ρ`,
`S(ρ) - Tr(H ρ) ≤ log Z(H)`, with exact identity
`S(ρ) - Tr(H ρ) = log Z(H) - D(ρ ‖ gibbsState H)`. -/
theorem gibbs_variational_identity {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H ρ : Matrix n n ℂ) (hH : H.IsHermitian) (hρ : IsState ρ) :
    vonNeumannEntropy ρ - (H * ρ).trace.re =
      Real.log (gibbsPartition H) - quantumRelativeEntropy ρ (gibbsState H) ∧
    vonNeumannEntropy ρ - (H * ρ).trace.re ≤ Real.log (gibbsPartition H) := by
  exact ⟨gibbs_identity hH hρ, gibbs_ineq hH hρ⟩

/-- Lemma 9.4 (Marginal-constrained free entropy): for any Hermitian `J` on `A` and feasible
target collar marginals `μ_i` (meaning there exists at least one state on `A` with `θ_{M_i} = μ_i`),
1. `P(J | μ)` is attained by some feasible state `θ` on `A`,
2. `P(J | μ) = inf_{Y_i} [log Z(J + ∑_i Y_i) + ∑_i Tr(Y_i μ_i)]`,
3. Under Assumption 9.2 (`SeparateFieldComparison G HAplus HAminus δ₀`),
   `P(HAplus | μ) ≥ P(HAminus | μ) - δ₀`. -/
theorem lem_9_4_proof (G : VariationalGeometry)
    (J : Matrix G.A G.A ℂ) (hJ : J.IsHermitian)
    (μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ)
    (hfeas : ∃ θ₀ : Matrix G.A G.A ℂ, IsState θ₀ ∧ ∀ i, G.traceToM i θ₀ = μ i) :
    (∃ θ : Matrix G.A G.A ℂ, IsState θ ∧ (∀ i, G.traceToM i θ = μ i) ∧
      vonNeumannEntropy θ - (J * θ).trace.re = constrainedFreeEntropy G J μ) ∧
    constrainedFreeEntropy G J μ = constrainedDualInf G J μ := by
  refine ⟨free_attained G hJ hfeas, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨_, fun _ => 0, fun _ => Matrix.isHermitian_zero, rfl⟩ ?_
    rintro r ⟨Y, hY, rfl⟩
    exact free_le_dual G hJ hfeas hY
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨Y, hY, hle⟩ := strong_duality G hJ hfeas hε
    refine le_trans (csInf_le ⟨constrainedFreeEntropy G J μ, ?_⟩ ⟨Y, hY, rfl⟩) hle
    rintro r ⟨Y', hY', rfl⟩
    exact free_le_dual G hJ hfeas hY'

/-- Lemma 9.4, monotonicity consequence under Assumption 9.2:
`P(H_A^+ | μ) ≥ P(H_A^- | μ) - δ₀`. -/
theorem lem_9_4_mono_proof (G : VariationalGeometry)
    (HAplus HAminus : Matrix G.A G.A ℂ)
    (hJp : HAplus.IsHermitian) (hJm : HAminus.IsHermitian)
    (δ₀ : ℝ) (hAssump : SeparateFieldComparison G HAplus HAminus δ₀)
    (μ : ∀ i : Fin G.p, Matrix (G.M i) (G.M i) ℂ)
    (hfeas : ∃ θ₀ : Matrix G.A G.A ℂ, IsState θ₀ ∧ ∀ i, G.traceToM i θ₀ = μ i) :
    constrainedFreeEntropy G HAplus μ ≥ constrainedFreeEntropy G HAminus μ - δ₀ := by
  rw [ge_iff_le, (lem_9_4_proof G HAplus hJp μ hfeas).2]
  refine le_csInf ⟨_, fun _ => 0, fun _ => Matrix.isHermitian_zero, rfl⟩ ?_
  rintro r ⟨Y, hY, rfl⟩
  have h1 := free_le_dual G hJm hfeas hY
  have h2 := hAssump Y hY
  linarith

end Lemma94

end ThermalTriviality
