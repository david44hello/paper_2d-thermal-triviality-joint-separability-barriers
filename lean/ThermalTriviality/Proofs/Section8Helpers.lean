-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.LatticeTheoremD
public import ThermalTriviality.Proofs.Duality
public import ThermalTriviality.Proofs.Section8Core
public import ThermalTriviality.Proofs.Section8Variance
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Section 8.4–8.5: Theorem D (Theorem 8.1) — Exponential Joint Multi-Test Separability

Proves **Theorem D** (`thm:D` / Theorem 8.1) in all three parts with **genuinely uniform**
constants `C, c > 0` quantified **outside** `(Λ, H, geom, A, F)` (depending only on the fixed
dimension, Hamiltonian, geometry, field, and generator-count parameters), from `GoITheoremDInputs`
together with Lemmas 8.2 and 8.3:
* **Polar reduction (§8.2 & §8.4):** `d_ρ(F† Q' F) = d_{ρ₀}(Q')` and product-unitary invariance of
  doubled-arm separability.
* **Theorem D(1):** `Q = (I + e^A) / 2`, no bound on `v` or line length.
* **Theorem D(2):** `Q = F† ((I + e^A) / 2) F` whenever `min(u, √(v w)) ≤ C₀ (v + g)`.
* **Theorem D(3):** `Q = F† [∫ e^{A(θ)} dπ(θ)] F` for any probability measure `π` on a bounded
  subset of `ℝ^k` (`k` fixed), commuting `A_r = ∑_i A_{ir}` on each arm, `v_r ≤ C₀ g` and
  `min(u_r, √(v_r w)) ≤ C₀ g`, via Carathéodory compactification, sequential Gaussian Kraus
  measurements on `ℝ^{p k}`, and soft assignment.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section PolarReduction

lemma kronPi_mul {p : ℕ} {α : Fin p → Type*} [∀ i, Fintype (α i)]
    (A B : ∀ i : Fin p, Matrix (α i) (α i) ℂ) :
    kronPi A * kronPi B = kronPi (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, kronPi]
  have hprod : ∀ j : ∀ i, α i,
      (∏ i : Fin p, A i (x i) (j i)) * (∏ i : Fin p, B i (j i) (y i)) =
      ∏ i : Fin p, (A i (x i) (j i) * B i (j i) (y i)) :=
    fun j => (Finset.prod_mul_distrib).symm
  simp_rw [hprod]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))).symm

lemma kronPi_conjTranspose {p : ℕ} {α : Fin p → Type*}
    (A : ∀ i : Fin p, Matrix (α i) (α i) ℂ) :
    (kronPi A)ᴴ = kronPi (fun i => (A i)ᴴ) := by
  ext x y
  simp [kronPi, conjTranspose_apply]

lemma kronPi_one {p : ℕ} {α : Fin p → Type*} [∀ i, DecidableEq (α i)] :
    kronPi (fun i : Fin p => (1 : Matrix (α i) (α i) ℂ)) = 1 := by
  ext x y
  simp only [kronPi, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma sepConeP_conj_kronPi {p : ℕ} {α : Fin p → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Fi : ∀ i : Fin p, Matrix (α i) (α i) ℂ)
    {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hσ : σ ∈ SepConeP α) :
    kronPi Fi * σ * (kronPi Fi)ᴴ ∈ SepConeP α := by
  unfold SepConeP at hσ ⊢
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    apply AddSubmonoid.subset_closure
    refine ⟨fun i => Fi i * A i * (Fi i)ᴴ, fun i => (hA i).mul_mul_conjTranspose_same (Fi i), ?_⟩
    rw [kronPi_conjTranspose, kronPi_mul, kronPi_mul]
  | zero =>
    rw [Matrix.mul_zero, Matrix.zero_mul]
    exact AddSubmonoid.zero_mem _
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact AddSubmonoid.add_mem _ hx hy

lemma traceNorm_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U X : Matrix n n ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    traceNorm (Uᴴ * X * U) = traceNorm X := by
  have hA : (Uᴴ * X * U)ᴴ * (Uᴴ * X * U) = Uᴴ * (Xᴴ * X) * U := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
  let uU : Matrix.unitaryGroup n ℂ := ⟨U, hU1, hU2⟩
  have htr1 : traceNorm (Uᴴ * X * U) = (CFC.sqrt ((Uᴴ * X * U)ᴴ * (Uᴴ * X * U))).trace.re := by
    rw [p1_trace_abs, CFC.abs, star_eq_conjTranspose]
  have htr2 : traceNorm X = (CFC.sqrt (Xᴴ * X)).trace.re := by
    rw [p1_trace_abs, CFC.abs, star_eq_conjTranspose]
  have hcfc : CFC.sqrt (Uᴴ * (Xᴴ * X) * U) = Uᴴ * CFC.sqrt (Xᴴ * X) * U := by
    have hnn : (0 : Matrix n n ℂ) ≤ Xᴴ * X := (posSemidef_conjTranspose_mul_self X).nonneg
    have hnn' : (0 : Matrix n n ℂ) ≤ Uᴴ * (Xᴴ * X) * U :=
      ((posSemidef_conjTranspose_mul_self X).conjTranspose_mul_mul_same U).nonneg
    have hsq : (Uᴴ * CFC.sqrt (Xᴴ * X) * U) * (Uᴴ * CFC.sqrt (Xᴴ * X) * U) =
        Uᴴ * (Xᴴ * X) * U := by
      calc (Uᴴ * CFC.sqrt (Xᴴ * X) * U) * (Uᴴ * CFC.sqrt (Xᴴ * X) * U)
          = Uᴴ * CFC.sqrt (Xᴴ * X) * (U * Uᴴ) * CFC.sqrt (Xᴴ * X) * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * (CFC.sqrt (Xᴴ * X) * CFC.sqrt (Xᴴ * X)) * U := by
            rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = Uᴴ * (Xᴴ * X) * U := by rw [CFC.sqrt_mul_sqrt_self _ hnn]
    have hge0 : (0 : Matrix n n ℂ) ≤ Uᴴ * CFC.sqrt (Xᴴ * X) * U :=
      ((CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.conjTranspose_mul_mul_same U).nonneg
    exact (CFC.sqrt_eq_iff (Uᴴ * (Xᴴ * X) * U) (Uᴴ * CFC.sqrt (Xᴴ * X) * U) hnn' hge0).mpr hsq
  rw [htr1, hA, hcfc, trace_mul_cycle, hU2, Matrix.one_mul, ← htr2]

/-- Section 8.2 polar reduction: for any invertible product operator `F = ⨂_i F_i` on `p` arms,
`Q' > 0`, and state `ρ`, `d_ρ(F† Q' F) = d_{F ρ F†}(Q')`. -/
theorem polar_reduction_sepDistP {p : ℕ} {α : Fin p → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ρ Q' : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (Fi : ∀ i : Fin p, Matrix (α i) (α i) ℂ)
    (hFi : ∀ i, IsUnit (Fi i)) (hQ' : Q'.PosDef) :
    let F := kronPi Fi
    sepDistP ρ (Fᴴ * Q' * F) = sepDistP (F * ρ * Fᴴ) Q' := by
  intro F
  let Finv : ∀ i : Fin p, Matrix (α i) (α i) ℂ := fun i => (Fi i)⁻¹
  have hF_inv_mul : kronPi Finv * F = 1 := by
    rw [kronPi_mul]
    have : (fun i => Finv i * Fi i) = fun i => 1 := funext fun i =>
      Matrix.nonsing_inv_mul (Fi i) ((Matrix.isUnit_iff_isUnit_det _).mp (hFi i))
    rw [this, kronPi_one]
  have hF_mul_inv : F * kronPi Finv = 1 := by
    rw [kronPi_mul]
    have : (fun i => Fi i * Finv i) = fun i => 1 := funext fun i =>
      Matrix.mul_nonsing_inv (Fi i) ((Matrix.isUnit_iff_isUnit_det _).mp (hFi i))
    rw [this, kronPi_one]
  have hF_unit : IsUnit F :=
    isUnit_iff_exists.mpr ⟨kronPi Finv, hF_mul_inv, hF_inv_mul⟩
  have hFQF_posDef : (Fᴴ * Q' * F).PosDef := by
    have h1 : (Fᴴ * Q' * F).PosSemidef := hQ'.posSemidef.conjTranspose_mul_mul_same F
    have hunit : IsUnit (Fᴴ * Q' * F) := by
      have hFstar : IsUnit Fᴴ := by
        refine isUnit_iff_exists.mpr ⟨(kronPi Finv)ᴴ, ?_, ?_⟩
        · rw [← conjTranspose_mul, hF_inv_mul, conjTranspose_one]
        · rw [← conjTranspose_mul, hF_mul_inv, conjTranspose_one]
      exact (hFstar.mul hQ'.isUnit).mul hF_unit
    exact h1.posDef_iff_isUnit.mpr hunit
  set R := psdSqrt (Fᴴ * Q' * F) with hR_def
  have hR_eq_cfc : R = CFC.sqrt (Fᴴ * Q' * F) := p1_sqrt hFQF_posDef.posSemidef
  have hR_herm : R.IsHermitian := by
    rw [hR_eq_cfc]; exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hR_sq : R * R = Fᴴ * Q' * F := by
    rw [hR_eq_cfc]; exact CFC.sqrt_mul_sqrt_self _ hFQF_posDef.posSemidef.nonneg
  have hR_unit : IsUnit R := by
    rw [hR_eq_cfc]
    exact (CFC.isUnit_sqrt_iff _ hFQF_posDef.posSemidef.nonneg).mpr hFQF_posDef.isUnit
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
  have hR_inv_herm : (R⁻¹)ᴴ = R⁻¹ := hR_herm.inv.eq
  set sQ := psdSqrt Q' with hsQ_def
  have hsQ_eq_cfc : sQ = CFC.sqrt Q' := p1_sqrt hQ'.posSemidef
  have hsQ_herm : sQ.IsHermitian := by
    rw [hsQ_eq_cfc]; exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsQ_sq : sQ * sQ = Q' := by
    rw [hsQ_eq_cfc]; exact CFC.sqrt_mul_sqrt_self _ hQ'.posSemidef.nonneg
  set U := sQ * F * R⁻¹ with hU_def
  have hU_star_mul : Uᴴ * U = 1 := by
    calc Uᴴ * U = (R⁻¹)ᴴ * Fᴴ * sQᴴ * (sQ * F * R⁻¹) := by
          simp [U, conjTranspose_mul, Matrix.mul_assoc]
      _ = R⁻¹ * Fᴴ * (sQ * sQ) * F * R⁻¹ := by
          rw [hR_inv_herm, hsQ_herm.eq]; simp [Matrix.mul_assoc]
      _ = R⁻¹ * (Fᴴ * Q' * F) * R⁻¹ := by rw [hsQ_sq]; simp [Matrix.mul_assoc]
      _ = R⁻¹ * (R * R) * R⁻¹ := by rw [hR_sq]
      _ = (R⁻¹ * R) * (R * R⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hR_inv_mul, hR_mul_inv, Matrix.mul_one]
  have hU_mul_star : U * Uᴴ = 1 := by
    have hdet : IsUnit U.det := by
      have h1 : (Uᴴ * U).det = 1 := by rw [hU_star_mul, det_one]
      rw [det_mul] at h1
      exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
    have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU_star_mul
    rw [← hinv]
    exact Matrix.mul_nonsing_inv U hdet
  have hR_eq : R = Uᴴ * sQ * F := by
    have hUR : U * R = sQ * F := by
      rw [hU_def, Matrix.mul_assoc, hR_inv_mul, Matrix.mul_one]
    calc R = 1 * R := (Matrix.one_mul R).symm
      _ = (Uᴴ * U) * R := by rw [hU_star_mul]
      _ = Uᴴ * (U * R) := Matrix.mul_assoc _ _ _
      _ = Uᴴ * sQ * F := by rw [hUR, Matrix.mul_assoc]
  have hR_eq_right : R = Fᴴ * sQ * U := by
    calc R = Rᴴ := hR_herm.eq.symm
      _ = (Uᴴ * sQ * F)ᴴ := by rw [hR_eq]
      _ = Fᴴ * sQ * U := by simp [conjTranspose_mul, hsQ_herm.eq, Matrix.mul_assoc]
  have htn : ∀ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ,
      traceNorm (R * (ρ - σ) * R) = traceNorm (sQ * (F * ρ * Fᴴ - F * σ * Fᴴ) * sQ) := by
    intro σ
    have hmat : R * (ρ - σ) * R = Uᴴ * (sQ * (F * ρ * Fᴴ - F * σ * Fᴴ) * sQ) * U := by
      calc R * (ρ - σ) * R
          = (Uᴴ * sQ * F) * (ρ - σ) * (Fᴴ * sQ * U) := by
            conv_lhs => arg 1; arg 1; rw [hR_eq]
            conv_lhs => arg 2; rw [hR_eq_right]
        _ = Uᴴ * (sQ * (F * ρ * Fᴴ - F * σ * Fᴴ) * sQ) * U := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hmat, traceNorm_conj_unitary U _ hU_star_mul hU_mul_star]
  let : Nonempty {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ // σ ∈ SepConeP α} :=
    ⟨⟨0, (AddSubmonoid.closure (productPSDP α)).zero_mem⟩⟩
  unfold sepDistP
  apply le_antisymm
  · apply le_ciInf
    intro ⟨σ', hσ'⟩
    have hmem : kronPi Finv * σ' * (kronPi Finv)ᴴ ∈ SepConeP α :=
      sepConeP_conj_kronPi Finv hσ'
    have hbdd : BddBelow (Set.range fun σ : {σ // σ ∈ SepConeP α} =>
        traceNorm (R * (ρ - σ.1) * R)) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _⟩
    have hle := ciInf_le hbdd ⟨kronPi Finv * σ' * (kronPi Finv)ᴴ, hmem⟩
    have hconj : F * (kronPi Finv * σ' * (kronPi Finv)ᴴ) * Fᴴ = σ' := by
      have hF_star : (kronPi Finv)ᴴ * Fᴴ = 1 := by
        rw [← conjTranspose_mul, hF_mul_inv, conjTranspose_one]
      calc F * (kronPi Finv * σ' * (kronPi Finv)ᴴ) * Fᴴ
          = (F * kronPi Finv) * σ' * ((kronPi Finv)ᴴ * Fᴴ) := by simp [Matrix.mul_assoc]
        _ = σ' := by rw [hF_mul_inv, hF_star, Matrix.one_mul, Matrix.mul_one]
    rw [htn, hconj] at hle
    exact hle
  · apply le_ciInf
    intro ⟨σ, hσ⟩
    have hmem : F * σ * Fᴴ ∈ SepConeP α := sepConeP_conj_kronPi Fi hσ
    have hbdd : BddBelow (Set.range fun σ' : {σ' // σ' ∈ SepConeP α} =>
        traceNorm (sQ * (F * ρ * Fᴴ - σ'.1) * sQ)) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _⟩
    have hle := ciInf_le hbdd ⟨F * σ * Fᴴ, hmem⟩
    rw [← htn σ] at hle
    exact hle

end PolarReduction

section MatrixNormAndEntropyHelpers

section OpNormHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ opNorm X :=
  norm_nonneg X

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_zero : opNorm (0 : Matrix n n ℂ) = 0 :=
  norm_zero

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_smul (c : ℂ) (X : Matrix n n ℂ) : opNorm (c • X) = ‖c‖ * opNorm X :=
  norm_smul c X

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_neg (X : Matrix n n ℂ) : opNorm (-X) = opNorm X :=
  norm_neg X

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_add (X Y : Matrix n n ℂ) : opNorm (X + Y) ≤ opNorm X + opNorm Y :=
  norm_add_le X Y

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_sub (X Y : Matrix n n ℂ) : opNorm (X - Y) ≤ opNorm X + opNorm Y :=
  norm_sub_le X Y

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) :=
  norm_sum_le s f

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_mul (X Y : Matrix n n ℂ) : opNorm (X * Y) ≤ opNorm X * opNorm Y :=
  Matrix.l2_opNorm_mul X Y

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_conjTranspose (X : Matrix n n ℂ) : opNorm Xᴴ = opNorm X :=
  Matrix.l2_opNorm_conjTranspose X

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_eq_0_iff (X : Matrix n n ℂ) : opNorm X = 0 ↔ X = 0 :=
  norm_eq_zero

open scoped Matrix.Norms.L2Operator in
lemma s8_opNorm_eq_clm (X : Matrix n n ℂ) :
    opNorm X = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X‖ :=
  (Matrix.l2_opNorm_toEuclideanCLM X).symm

lemma s8_opNorm_le_iff_sum (X : Matrix n n ℂ) {k : ℝ} (hk : 0 ≤ k) :
    opNorm X ≤ k ↔ ∀ v : n → ℂ, ∑ i : n, ‖(X *ᵥ v) i‖ ^ 2 ≤ k ^ 2 * ∑ j : n, ‖v j‖ ^ 2 := by
  have hT : ∀ v : EuclideanSpace ℂ n,
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X v‖ ^ 2 =
        ∑ i : n, ‖(X *ᵥ WithLp.ofLp v) i‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (congrFun (Matrix.ofLp_toEuclideanCLM X v) i)
  rw [s8_opNorm_eq_clm]
  constructor
  · intro h v
    let ve : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have h1 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X ve‖ ≤ k * ‖ve‖ :=
      (ContinuousLinearMap.le_opNorm _ ve).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg ve))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, hT ve, EuclideanSpace.norm_sq_eq] at h2
    exact h2
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hk fun v => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg v))).mp ?_
    rw [mul_pow, hT, EuclideanSpace.norm_sq_eq]
    exact h (WithLp.ofLp v)

lemma s8_opNorm_one_le : opNorm (1 : Matrix n n ℂ) ≤ 1 := by
  rw [s8_opNorm_le_iff_sum _ zero_le_one]
  intro v
  simp

lemma s8_opNorm_transpose_le {a : Type*} [Fintype a] [DecidableEq a]
    (M : Matrix a a ℂ) : opNorm Mᵀ ≤ opNorm M := by
  rw [← s8_opNorm_conjTranspose M]
  rw [s8_opNorm_le_iff_sum Mᵀ (s8_opNorm_nonneg Mᴴ)]
  intro v
  have h1 := (s8_opNorm_le_iff_sum Mᴴ (s8_opNorm_nonneg Mᴴ)).mp le_rfl (star v)
  have hmv : ∀ i : a, ‖(Mᵀ *ᵥ v) i‖ = ‖(Mᴴ *ᵥ star v) i‖ := by
    intro i
    have heq : (Mᵀ *ᵥ v) i = star ((Mᴴ *ᵥ star v) i) := by
      simp [mulVec, dotProduct, conjTranspose_apply, transpose_apply]
    rw [heq, norm_star]
  have hv : ∑ j : a, ‖(star v) j‖ ^ 2 = ∑ j : a, ‖v j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => by simp
  simp_rw [hmv]
  rwa [hv] at h1

lemma s8_opNorm_transpose (X : Matrix n n ℂ) : opNorm Xᵀ = opNorm X :=
  le_antisymm (s8_opNorm_transpose_le X) (by simpa using s8_opNorm_transpose_le Xᵀ)

lemma s8_star_mul_self_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h := Complex.conj_mul' z
  rw [Complex.ofReal_pow]
  exact h

omit [DecidableEq n] in
lemma s8_dot_self (v : n → ℂ) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, s8_star_mul_self_c]

lemma s8_opNorm_le_iff_psd (X : Matrix n n ℂ) {k : ℝ} (hk : 0 ≤ k) :
    opNorm X ≤ k ↔ (((k ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X).PosSemidef := by
  have key : ∀ v : n → ℂ,
      star v ⬝ᵥ ((((k ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X) *ᵥ v) =
        ((k ^ 2 * ∑ j, ‖v j‖ ^ 2 - ∑ i, ‖(X *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      s8_dot_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      s8_dot_self, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
  have hherm : (((k ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      conjTranspose_mul, conjTranspose_conjTranspose]
    congr 2
    exact Complex.conj_ofReal _
  rw [s8_opNorm_le_iff_sum X hk]
  constructor
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v => ?_
    rw [key]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h v))
  · intro h v
    have h1 := h.dotProduct_mulVec_nonneg v
    rw [key] at h1
    exact sub_nonneg.mp (Complex.zero_le_real.mp h1)

lemma s8_opNorm_unitary_le_one {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : opNorm U ≤ 1 := by
  rw [s8_opNorm_le_iff_psd U zero_le_one, hU]
  simp [PosSemidef.zero]

lemma s8_opNorm_submatrix_equiv_le {a' n' : Type*} [Fintype a'] [DecidableEq a']
    [Fintype n'] [DecidableEq n'] (f₁ f₂ : a' ≃ n') (M : Matrix n' n' ℂ) :
    opNorm (M.submatrix f₁ f₂) ≤ opNorm M := by
  rw [s8_opNorm_le_iff_sum _ (s8_opNorm_nonneg M)]
  intro v
  have h1 := (s8_opNorm_le_iff_sum M (s8_opNorm_nonneg M)).mp le_rfl (v ∘ f₂.symm)
  have hsum_in : ∑ j : n', ‖(v ∘ f₂.symm) j‖ ^ 2 = ∑ j : a', ‖v j‖ ^ 2 := by
    rw [← f₂.sum_comp]
    simp
  have hsum_out : ∑ i : a', ‖((M.submatrix f₁ f₂) *ᵥ v) i‖ ^ 2 =
      ∑ i : n', ‖(M *ᵥ (v ∘ f₂.symm)) i‖ ^ 2 := by
    rw [← f₁.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    rw [← f₂.sum_comp]
    simp
  rw [hsum_out]
  rwa [hsum_in] at h1

lemma s8_opNorm_submatrix_equiv {a : Type*} [Fintype a] [DecidableEq a]
    (e₁ e₂ : a ≃ n) (X : Matrix n n ℂ) :
    opNorm (X.submatrix e₁ e₂) = opNorm X := by
  refine le_antisymm (s8_opNorm_submatrix_equiv_le e₁ e₂ X) ?_
  have hX : X = (X.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by
    ext i j; simp
  conv_lhs => rw [hX]
  exact s8_opNorm_submatrix_equiv_le e₁.symm e₂.symm _

lemma s8_opNorm_kron_one {d_env : Type*} [Fintype d_env] [DecidableEq d_env]
    (A : Matrix n n ℂ) : opNorm (A ⊗ₖ (1 : Matrix d_env d_env ℂ)) ≤ opNorm A := by
  rw [s8_opNorm_le_iff_sum _ (s8_opNorm_nonneg A)]
  intro v
  have hswap : ∑ p : n × d_env, ‖((A ⊗ₖ (1 : Matrix d_env d_env ℂ)) *ᵥ v) p‖ ^ 2 =
      ∑ e : d_env, ∑ i : n, ‖(A *ᵥ fun j => v (j, e)) i‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
    congr 2
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ he'; simp [Ne.symm he']
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hswap]
  calc ∑ e : d_env, ∑ i : n, ‖(A *ᵥ fun j => v (j, e)) i‖ ^ 2
      ≤ ∑ e : d_env, (opNorm A) ^ 2 * ∑ j : n, ‖v (j, e)‖ ^ 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        exact (s8_opNorm_le_iff_sum A (s8_opNorm_nonneg A)).mp le_rfl (fun j => v (j, e))
    _ = (opNorm A) ^ 2 * ∑ p : n × d_env, ‖v p‖ ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]

end OpNormHelpers

section HSNormAndTraceNormHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma s8_trace_conjTranspose_mul_self_eq (X : Matrix n n ℂ) :
    (Xᴴ * X).trace.re = ∑ i : n, ∑ j : n, ‖X i j‖ ^ 2 := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [s8_star_mul_self_c, Complex.ofReal_re]

omit [DecidableEq n] in
lemma s8_trace_conjTranspose_mul_self_nonneg (X : Matrix n n ℂ) :
    0 ≤ (Xᴴ * X).trace.re := by
  rw [s8_trace_conjTranspose_mul_self_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq n] in
lemma s8_hsNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ hsNorm X :=
  Real.sqrt_nonneg _

omit [DecidableEq n] in
lemma s8_hsNorm_sq (X : Matrix n n ℂ) : hsNorm X ^ 2 = (Xᴴ * X).trace.re :=
  Real.sq_sqrt (s8_trace_conjTranspose_mul_self_nonneg X)

lemma s8_hsNorm_zero : hsNorm (0 : Matrix n n ℂ) = 0 := by
  simp [hsNorm]

omit [DecidableEq n] in
lemma s8_hsNorm_conjTranspose (X : Matrix n n ℂ) : hsNorm Xᴴ = hsNorm X := by
  unfold hsNorm
  rw [conjTranspose_conjTranspose, trace_mul_comm]

omit [DecidableEq n] in
lemma s8_hsNorm_smul (c : ℂ) (X : Matrix n n ℂ) : hsNorm (c • X) = ‖c‖ * hsNorm X := by
  refine (sq_eq_sq₀ (s8_hsNorm_nonneg _) (mul_nonneg (norm_nonneg c) (s8_hsNorm_nonneg X))).mp ?_
  rw [mul_pow, s8_hsNorm_sq, s8_hsNorm_sq, s8_trace_conjTranspose_mul_self_eq,
    s8_trace_conjTranspose_mul_self_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_pow]

omit [DecidableEq n] in
lemma s8_norm_trace_mul_le_hsNorm (X Y : Matrix n n ℂ) :
    ‖(X * Y).trace‖ ≤ hsNorm X * hsNorm Y := by
  rw [trace]
  simp only [diag_apply, mul_apply]
  calc ‖∑ i : n, ∑ j : n, X i j * Y j i‖
      ≤ ∑ i : n, ‖∑ j : n, X i j * Y j i‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, ∑ j : n, ‖X i j * Y j i‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ p : n × n, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ Real.sqrt (∑ p : n × n, ‖X p.1 p.2‖ ^ 2) *
        Real.sqrt (∑ p : n × n, ‖Y p.2 p.1‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = hsNorm X * hsNorm Y := by
        congr 1
        · rw [hsNorm, s8_trace_conjTranspose_mul_self_eq, Fintype.sum_prod_type]
        · rw [hsNorm, s8_trace_conjTranspose_mul_self_eq, Fintype.sum_prod_type, Finset.sum_comm]

omit [DecidableEq n] in
lemma s8_hsNorm_triangle (X Y : Matrix n n ℂ) :
    hsNorm (X + Y) ≤ hsNorm X + hsNorm Y := by
  refine (sq_le_sq₀ (s8_hsNorm_nonneg _) (add_nonneg (s8_hsNorm_nonneg _) (s8_hsNorm_nonneg _))).mp ?_
  rw [s8_hsNorm_sq]
  have hexp : ((X + Y)ᴴ * (X + Y)).trace.re =
      (Xᴴ * X).trace.re + (Yᴴ * Y).trace.re + ((Xᴴ * Y).trace.re + (Yᴴ * X).trace.re) := by
    simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re]
    ring
  have hcs1 : (Xᴴ * Y).trace.re ≤ hsNorm X * hsNorm Y := by
    calc (Xᴴ * Y).trace.re ≤ ‖(Xᴴ * Y).trace‖ := Complex.re_le_norm _
      _ ≤ hsNorm Xᴴ * hsNorm Y := s8_norm_trace_mul_le_hsNorm Xᴴ Y
      _ = hsNorm X * hsNorm Y := by rw [s8_hsNorm_conjTranspose]
  have hcs2 : (Yᴴ * X).trace.re ≤ hsNorm X * hsNorm Y := by
    calc (Yᴴ * X).trace.re ≤ ‖(Yᴴ * X).trace‖ := Complex.re_le_norm _
      _ ≤ hsNorm Yᴴ * hsNorm X := s8_norm_trace_mul_le_hsNorm Yᴴ X
      _ = hsNorm X * hsNorm Y := by rw [s8_hsNorm_conjTranspose, mul_comm]
  rw [hexp, add_sq, s8_hsNorm_sq, s8_hsNorm_sq]
  linarith

lemma s8_hsNorm_mul_opNorm_left (A X : Matrix n n ℂ) :
    hsNorm (A * X) ≤ opNorm A * hsNorm X := by
  refine (sq_le_sq₀ (s8_hsNorm_nonneg _)
    (mul_nonneg (s8_opNorm_nonneg A) (s8_hsNorm_nonneg X))).mp ?_
  rw [mul_pow, s8_hsNorm_sq, s8_hsNorm_sq]
  have hpsd := ((s8_opNorm_le_iff_psd A (s8_opNorm_nonneg A)).mp le_rfl).conjTranspose_mul_mul_same X
  have htr := (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
    Matrix.mul_assoc] at htr
  have heq : (A * X)ᴴ * (A * X) = Xᴴ * (Aᴴ * (A * X)) := by
    simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]
  linarith

lemma s8_hsNorm_mul_opNorm_right (X B : Matrix n n ℂ) :
    hsNorm (X * B) ≤ hsNorm X * opNorm B := by
  rw [← s8_hsNorm_conjTranspose (X * B), conjTranspose_mul]
  calc hsNorm (Bᴴ * Xᴴ) ≤ opNorm Bᴴ * hsNorm Xᴴ := s8_hsNorm_mul_opNorm_left Bᴴ Xᴴ
    _ = hsNorm X * opNorm B := by
        rw [s8_opNorm_conjTranspose, s8_hsNorm_conjTranspose, mul_comm]

lemma s8_hsNorm_unitary_left {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    hsNorm (U * X) = hsNorm X := by
  unfold hsNorm
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U X, hU, Matrix.one_mul]

lemma s8_hsNorm_unitary_right {V : Matrix n n ℂ} (hV : V * Vᴴ = 1) (X : Matrix n n ℂ) :
    hsNorm (X * V) = hsNorm X := by
  rw [← s8_hsNorm_conjTranspose (X * V), conjTranspose_mul, s8_hsNorm_unitary_left,
    s8_hsNorm_conjTranspose]
  simpa using hV

/-- Variational upper bound for `traceNorm`: `‖Tr(M W)‖ ≤ traceNorm M` whenever `opNorm W ≤ 1`. -/
lemma s8_norm_trace_mul_le_traceNorm (M W : Matrix n n ℂ) (hW : opNorm W ≤ 1) :
    ‖(M * W).trace‖ ≤ traceNorm M := by
  have hA := isHermitian_conjTranspose_mul_self M
  set V : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hV
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
  have hV_star : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
  have htr : (M * W).trace = (Vᴴ * (W * M) * V).trace := by
    rw [trace_mul_comm M W, trace_mul_comm (Vᴴ * (W * M)) V, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  rw [htr, trace]
  simp only [diag_apply]
  calc ‖∑ i : n, (Vᴴ * (W * M) * V) i i‖
      ≤ ∑ i : n, ‖(Vᴴ * (W * M) * V) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, Real.sqrt (hA.eigenvalues i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hentry : (Vᴴ * (W * M) * V) i i =
          ∑ k : n, star ((Wᴴ * V) k i) * (M * V) k i := by
        have h1 : Vᴴ * (W * M) * V = (Wᴴ * V)ᴴ * (M * V) := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
        rw [h1, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [conjTranspose_apply]
      rw [hentry]
      have hcs : ‖∑ k : n, star ((Wᴴ * V) k i) * (M * V) k i‖ ≤
          Real.sqrt (∑ k : n, ‖(Wᴴ * V) k i‖ ^ 2) * Real.sqrt (∑ k : n, ‖(M * V) k i‖ ^ 2) := by
        calc ‖∑ k : n, star ((Wᴴ * V) k i) * (M * V) k i‖
            ≤ ∑ k : n, ‖star ((Wᴴ * V) k i) * (M * V) k i‖ := norm_sum_le _ _
          _ = ∑ k : n, ‖(Wᴴ * V) k i‖ * ‖(M * V) k i‖ :=
              Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
          _ ≤ Real.sqrt (∑ k : n, ‖(Wᴴ * V) k i‖ ^ 2) *
              Real.sqrt (∑ k : n, ‖(M * V) k i‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      have hVcol : ∑ k : n, ‖V k i‖ ^ 2 = 1 := by
        have hdiag : (Vᴴ * V) i i = 1 := by rw [hV_star, one_apply_eq]
        have hre1 : ((Vᴴ * V) i i).re = 1 := by rw [hdiag]; simp
        rw [← hre1, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_apply, s8_star_mul_self_c, Complex.ofReal_re]
      have hnorm1 : ∑ k : n, ‖(Wᴴ * V) k i‖ ^ 2 ≤ 1 := by
        have hW' : opNorm Wᴴ ≤ 1 := by rwa [s8_opNorm_conjTranspose]
        have h1 := (s8_opNorm_le_iff_sum Wᴴ zero_le_one).mp hW' (fun k => V k i)
        rw [one_pow, one_mul, hVcol] at h1
        have hsum_eq : ∑ k : n, ‖(Wᴴ * V) k i‖ ^ 2 = ∑ k : n, ‖(Wᴴ *ᵥ fun l => V l i) k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by simp [Matrix.mul_apply, mulVec, dotProduct]
        rwa [hsum_eq]
      have hnorm2 : ∑ k : n, ‖(M * V) k i‖ ^ 2 = hA.eigenvalues i := by
        have hspec := hA.spectral_theorem
        have hD : Vᴴ * (Mᴴ * M) * V = diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
          conv_lhs => rw [hspec]
          simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, ← hV,
            ← star_eq_conjTranspose, Matrix.mul_assoc]
          have h1 : star V * V = 1 := hV_star
          rw [← Matrix.mul_assoc (star V) V, h1, Matrix.one_mul, Matrix.mul_one]
          rfl
        have hre2 : ((Vᴴ * (Mᴴ * M) * V) i i).re = hA.eigenvalues i := by
          rw [hD, diagonal_apply_eq]; simp
        have heq : (M * V)ᴴ * (M * V) = Vᴴ * (Mᴴ * M) * V := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
        rw [← hre2, ← heq, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_apply, s8_star_mul_self_c, Complex.ofReal_re]
      have hsqrt1 : Real.sqrt (∑ k : n, ‖(Wᴴ * V) k i‖ ^ 2) ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hnorm1
      rw [hnorm2] at hcs
      exact hcs.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsqrt1)

/-- Variational attainment for `traceNorm`: there exists `W` with `opNorm W ≤ 1` and
`Re Tr(M W) = traceNorm M`. -/
lemma s8_exists_opNorm_le_one_trace_eq_traceNorm (M : Matrix n n ℂ) :
    ∃ W : Matrix n n ℂ, opNorm W ≤ 1 ∧ (M * W).trace.re = traceNorm M := by
  have hA := isHermitian_conjTranspose_mul_self M
  have hA_psd := posSemidef_conjTranspose_mul_self M
  let V : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
  have hV_star : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
  let σ : n → ℝ := fun i => Real.sqrt (hA.eigenvalues i)
  let d_inv : n → ℝ := fun i => if σ i = 0 then 0 else (σ i)⁻¹
  let D_inv : Matrix n n ℂ := diagonal (fun i => ((d_inv i : ℝ) : ℂ))
  have hD_herm : D_invᴴ = D_inv := by
    rw [diagonal_conjTranspose]
    congr 1; funext i; simp
  have hD_spec : Vᴴ * (Mᴴ * M) * V = diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
    have hspec := hA.spectral_theorem
    conv_lhs => rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, V, star_eq_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV_star, Matrix.one_mul, Matrix.mul_one]
    rfl
  let W : Matrix n n ℂ := V * D_inv * Vᴴ * Mᴴ
  refine ⟨W, ?_, ?_⟩
  · rw [← s8_opNorm_conjTranspose W, s8_opNorm_le_iff_psd Wᴴ zero_le_one,
      conjTranspose_conjTranspose]
    have hWW : W * Wᴴ = V * diagonal (fun i => if σ i = 0 then (0 : ℂ) else (1 : ℂ)) * Vᴴ := by
      dsimp only [W]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hD_herm, Matrix.mul_assoc]
      have hmid : D_inv * (Vᴴ * (Mᴴ * (M * (V * (D_inv * Vᴴ))))) =
          D_inv * (Vᴴ * (Mᴴ * M) * V) * D_inv * Vᴴ := by simp [Matrix.mul_assoc]
      rw [hmid, hD_spec]
      dsimp only [D_inv]
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, d_inv]
        by_cases h0 : σ i = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          have hsq : σ i * σ i = hA.eigenvalues i :=
            Real.mul_self_sqrt (hA_psd.eigenvalues_nonneg i)
          have hne : ((σ i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
          rw [← hsq]
          push_cast
          field_simp
      · simp [hij]
    have hdiff : ((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - W * Wᴴ =
        V * diagonal (fun i => if σ i = 0 then (1 : ℂ) else (0 : ℂ)) * Vᴴ := by
      rw [one_pow, Complex.ofReal_one, one_smul, hWW, sub_eq_iff_eq_add,
        ← Matrix.add_mul, ← Matrix.mul_add]
      have hdiag_sum : diagonal (fun i => if σ i = 0 then (1 : ℂ) else (0 : ℂ)) +
          diagonal (fun i => if σ i = 0 then (0 : ℂ) else (1 : ℂ)) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij; by_cases h0 : σ i = 0 <;> simp [h0]
        · simp [hij]
      rw [hdiag_sum, Matrix.mul_one, hVV]
    rw [hdiff]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same V
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [trace_mul_comm M W]
    have hWM : W * M = V * diagonal (fun i => ((σ i : ℝ) : ℂ)) * Vᴴ := by
      dsimp only [W]
      have hmid : V * D_inv * Vᴴ * Mᴴ * M = V * (D_inv * (Vᴴ * (Mᴴ * M) * V)) * Vᴴ := by
        calc V * D_inv * Vᴴ * Mᴴ * M
            = (V * D_inv * Vᴴ * Mᴴ * M) * (V * Vᴴ) := by rw [hVV, Matrix.mul_one]
          _ = V * (D_inv * (Vᴴ * (Mᴴ * M) * V)) * Vᴴ := by simp [Matrix.mul_assoc]
      rw [hmid, hD_spec]
      dsimp only [D_inv]
      rw [diagonal_mul_diagonal]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, d_inv]
        by_cases h0 : σ i = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          have hsq : σ i * σ i = hA.eigenvalues i :=
            Real.mul_self_sqrt (hA_psd.eigenvalues_nonneg i)
          have hne : ((σ i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
          rw [← hsq]
          push_cast
          field_simp
      · simp [hij]
    rw [hWM, trace_mul_cycle, hV_star, Matrix.one_mul, trace_diagonal, Complex.re_sum]
    simp [traceNorm, σ]

lemma s8_traceNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ traceNorm X :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma s8_traceNorm_zero : traceNorm (0 : Matrix n n ℂ) = 0 := by
  obtain ⟨W, _, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm (0 : Matrix n n ℂ)
  rw [← htr, Matrix.zero_mul, trace_zero, Complex.zero_re]

lemma s8_traceNorm_smul (c : ℂ) (X : Matrix n n ℂ) :
    traceNorm (c • X) = ‖c‖ * traceNorm X := by
  by_cases hc : c = 0
  · subst hc; simp [s8_traceNorm_zero]
  · apply le_antisymm
    · obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm (c • X)
      rw [← htr, Matrix.smul_mul, trace_smul, smul_eq_mul]
      calc (c * (X * W).trace).re ≤ ‖c * (X * W).trace‖ := Complex.re_le_norm _
        _ = ‖c‖ * ‖(X * W).trace‖ := norm_mul _ _
        _ ≤ ‖c‖ * traceNorm X :=
            mul_le_mul_of_nonneg_left (s8_norm_trace_mul_le_traceNorm X W hW) (norm_nonneg c)
    · obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm X
      let phase : ℂ := ((‖c‖ : ℝ) : ℂ) / c
      have hphase_norm : ‖phase‖ = 1 := by
        dsimp only [phase]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c),
          div_self (norm_ne_zero_iff.mpr hc)]
      have hW' : opNorm (phase • W) ≤ 1 := by
        rw [s8_opNorm_smul, hphase_norm, one_mul]; exact hW
      have hcphase : c * phase = ((‖c‖ : ℝ) : ℂ) := mul_div_cancel₀ _ hc
      have hle := (Complex.re_le_norm _).trans
        (s8_norm_trace_mul_le_traceNorm (c • X) (phase • W) hW')
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcphase, trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, htr] at hle
      exact hle

lemma s8_traceNorm_neg (X : Matrix n n ℂ) : traceNorm (-X) = traceNorm X := by
  have : -X = (-1 : ℂ) • X := by simp
  rw [this, s8_traceNorm_smul, norm_neg, norm_one, one_mul]

lemma s8_traceNorm_conjTranspose (X : Matrix n n ℂ) : traceNorm Xᴴ = traceNorm X := by
  have hle : ∀ M : Matrix n n ℂ, traceNorm Mᴴ ≤ traceNorm M := by
    intro M
    obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm Mᴴ
    rw [← htr]
    have hW' : opNorm Wᴴ ≤ 1 := by rwa [s8_opNorm_conjTranspose]
    have hconj : (Mᴴ * W).trace.re = (M * Wᴴ).trace.re := by
      have : (Mᴴ * W).trace = star (M * Wᴴ).trace := by
        rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    rw [hconj]
    exact (Complex.re_le_norm _).trans (s8_norm_trace_mul_le_traceNorm M Wᴴ hW')
  exact le_antisymm (hle X) (by simpa using hle Xᴴ)

lemma s8_traceNorm_triangle (X Y : Matrix n n ℂ) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm (X + Y)
  rw [← htr, Matrix.add_mul, trace_add, Complex.add_re]
  exact add_le_add
    ((Complex.re_le_norm _).trans (s8_norm_trace_mul_le_traceNorm X W hW))
    ((Complex.re_le_norm _).trans (s8_norm_trace_mul_le_traceNorm Y W hW))

lemma s8_traceNorm_sub_le (X Z Y : Matrix n n ℂ) :
    traceNorm (X - Y) ≤ traceNorm (X - Z) + traceNorm (Z - Y) := by
  have : X - Y = (X - Z) + (Z - Y) := by abel
  rw [this]
  exact s8_traceNorm_triangle _ _

lemma s8_traceNorm_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [s8_traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (s8_traceNorm_triangle _ _).trans (add_le_add le_rfl ih)

lemma s8_traceNorm_mul_opNorm_left (A X : Matrix n n ℂ) :
    traceNorm (A * X) ≤ opNorm A * traceNorm X := by
  by_cases hA : opNorm A = 0
  · have hA0 : A = 0 := (s8_opNorm_eq_0_iff A).mp hA
    rw [hA0, Matrix.zero_mul, s8_opNorm_zero, zero_mul, s8_traceNorm_zero]
  · have hApos : 0 < opNorm A := lt_of_le_of_ne (s8_opNorm_nonneg A) (Ne.symm hA)
    obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm (A * X)
    let W' : Matrix n n ℂ := (((opNorm A)⁻¹ : ℝ) : ℂ) • (W * A)
    have hW' : opNorm W' ≤ 1 := by
      dsimp only [W']
      rw [s8_opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hApos.le)]
      calc (opNorm A)⁻¹ * opNorm (W * A)
          ≤ (opNorm A)⁻¹ * (opNorm W * opNorm A) :=
            mul_le_mul_of_nonneg_left (s8_opNorm_mul W A) (inv_nonneg.mpr hApos.le)
        _ = opNorm W := by field_simp
        _ ≤ 1 := hW
    have heq : ((A * X) * W).trace.re = opNorm A * (X * W').trace.re := by
      dsimp only [W']
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← mul_assoc,
        mul_inv_cancel₀ hApos.ne', one_mul, Matrix.mul_assoc, trace_mul_comm A (X * W),
        Matrix.mul_assoc]
    rw [← htr, heq]
    exact mul_le_mul_of_nonneg_left
      ((Complex.re_le_norm _).trans (s8_norm_trace_mul_le_traceNorm X W' hW')) hApos.le

lemma s8_traceNorm_mul_opNorm_right (X B : Matrix n n ℂ) :
    traceNorm (X * B) ≤ traceNorm X * opNorm B := by
  rw [← s8_traceNorm_conjTranspose (X * B), conjTranspose_mul]
  calc traceNorm (Bᴴ * Xᴴ) ≤ opNorm Bᴴ * traceNorm Xᴴ := s8_traceNorm_mul_opNorm_left Bᴴ Xᴴ
    _ = traceNorm X * opNorm B := by
        rw [s8_opNorm_conjTranspose, s8_traceNorm_conjTranspose, mul_comm]

lemma s8_traceNorm_mul_le_hsNorm (X Y : Matrix n n ℂ) :
    traceNorm (X * Y) ≤ hsNorm X * hsNorm Y := by
  obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm (X * Y)
  rw [← htr, Matrix.mul_assoc]
  calc (X * (Y * W)).trace.re ≤ ‖(X * (Y * W)).trace‖ := Complex.re_le_norm _
    _ ≤ hsNorm X * hsNorm (Y * W) := s8_norm_trace_mul_le_hsNorm X (Y * W)
    _ ≤ hsNorm X * (hsNorm Y * opNorm W) :=
        mul_le_mul_of_nonneg_left (s8_hsNorm_mul_opNorm_right Y W) (s8_hsNorm_nonneg X)
    _ ≤ hsNorm X * (hsNorm Y * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (s8_hsNorm_nonneg Y))
          (s8_hsNorm_nonneg X)
    _ = hsNorm X * hsNorm Y := by rw [mul_one]

lemma s8_traceNorm_posSemidef {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    traceNorm P = P.trace.re := by
  apply le_antisymm
  · refine p1_trace_le P P ?_ ?_
    · rw [← two_smul ℂ P]
      exact hP.smul (by norm_num)
    · rw [sub_self]; exact PosSemidef.zero
  · have h1 := (Complex.re_le_norm _).trans (s8_norm_trace_mul_le_traceNorm P 1 s8_opNorm_one_le)
    rwa [Matrix.mul_one] at h1

lemma s8_traceNorm_sub_posSemidef_le {P N : Matrix n n ℂ}
    (hP : P.PosSemidef) (hN : N.PosSemidef) :
    traceNorm (P - N) ≤ P.trace.re + N.trace.re := by
  calc traceNorm (P - N) = traceNorm (P + (-N)) := by rw [sub_eq_add_neg]
    _ ≤ traceNorm P + traceNorm (-N) := s8_traceNorm_triangle P (-N)
    _ = P.trace.re + N.trace.re := by
        rw [s8_traceNorm_neg, s8_traceNorm_posSemidef hP, s8_traceNorm_posSemidef hN]

lemma s8_hermitian_posNeg_decomp {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ∃ P N : Matrix n n ℂ,
      P.PosSemidef ∧ N.PosSemidef ∧ X = P - N ∧ P.trace.re + N.trace.re = traceNorm X := by
  refine ⟨X⁺, X⁻, (CFC.posPart_nonneg X).posSemidef,
    (CFC.negPart_nonneg X).posSemidef, (CFC.posPart_sub_negPart X hX.isSelfAdjoint).symm, ?_⟩
  rw [p1_trace_abs, ← CFC.posPart_add_negPart X hX.isSelfAdjoint, trace_add, Complex.add_re]

/-- Partial trace along any equivalence `e : P × D ≃ T` contracts `traceNorm`. -/
lemma s8_traceNorm_mg_le {P D T : Type*} [Fintype P] [DecidableEq P]
    [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    (e : P × D ≃ T) (X : Matrix T T ℂ) :
    traceNorm (Matrix.of fun a b : P => ∑ d : D, X (e (a, d)) (e (b, d))) ≤ traceNorm X := by
  let M : Matrix P P ℂ := Matrix.of fun a b : P => ∑ d : D, X (e (a, d)) (e (b, d))
  obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm M
  let W_lift : Matrix T T ℂ := (W ⊗ₖ (1 : Matrix D D ℂ)).submatrix e.symm e.symm
  have hW_lift : opNorm W_lift ≤ 1 := by
    dsimp only [W_lift]
    rw [s8_opNorm_submatrix_equiv e.symm e.symm]
    exact (s8_opNorm_kron_one W).trans hW
  have htr_eq : (M * W).trace = (X * W_lift).trace := by
    unfold trace
    simp only [diag_apply, mul_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    symm
    calc ∑ a : P, ∑ d : D, ∑ t : T, X (e (a, d)) t * W_lift t (e (a, d))
        = ∑ a : P, ∑ d : D, ∑ b : P, X (e (a, d)) (e (b, d)) * W b a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
          rw [← e.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single d]
          · simp [W_lift, kroneckerMap_apply]
          · intro d' _ hd'
            simp [W_lift, kroneckerMap_apply, one_apply, hd']
          · intro h; exact absurd (Finset.mem_univ d) h
      _ = ∑ a : P, ∑ b : P, M a b * W b a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [M, Finset.sum_mul]
  change traceNorm M ≤ traceNorm X
  rw [← htr, htr_eq]
  exact (Complex.re_le_norm _).trans (s8_norm_trace_mul_le_traceNorm X W_lift hW_lift)

lemma s8_traceNorm_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) (X : Matrix n n ℂ) :
    traceNorm (X.submatrix e e) = traceNorm X := by
  let e1 : m × Unit ≃ n := (Equiv.prodPUnit m).trans e
  have h1 := s8_traceNorm_mg_le e1 X
  have hM1 : (Matrix.of fun a b : m => ∑ d : Unit, X (e1 (a, d)) (e1 (b, d))) = X.submatrix e e := by
    ext a b; simp [e1]
  rw [hM1] at h1
  let e2 : n × Unit ≃ m := (Equiv.prodPUnit n).trans e.symm
  have h2 := s8_traceNorm_mg_le e2 (X.submatrix e e)
  have hM2 : (Matrix.of fun a b : n => ∑ d : Unit, (X.submatrix e e) (e2 (a, d)) (e2 (b, d))) = X := by
    ext a b; simp [e2]
  rw [hM2] at h2
  exact le_antisymm h1 h2

lemma s8_traceNorm_vecMulVec_le {N : Type*} [Fintype N] [DecidableEq N]
    (u v : N → ℂ) :
    traceNorm (vecMulVec u (star v)) ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm (vecMulVec u (star v))
  rw [← htr]
  have htr_eq : (vecMulVec u (star v) * W).trace = ∑ j : N, star (v j) * (W *ᵥ u) j := by
    simp only [trace, diag_apply, mul_apply, vecMulVec_apply, Pi.star_apply, mulVec, dotProduct,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hWu : Real.sqrt (∑ j : N, ‖(W *ᵥ u) j‖ ^ 2) ≤ Real.sqrt (∑ i : N, ‖u i‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    have h1 := (s8_opNorm_le_iff_sum W zero_le_one).mp hW u
    simpa using h1
  calc (vecMulVec u (star v) * W).trace.re
      ≤ ‖(vecMulVec u (star v) * W).trace‖ := Complex.re_le_norm _
    _ = ‖∑ j : N, star (v j) * (W *ᵥ u) j‖ := by rw [htr_eq]
    _ ≤ ∑ j : N, ‖star (v j) * (W *ᵥ u) j‖ := norm_sum_le _ _
    _ = ∑ j : N, ‖v j‖ * ‖(W *ᵥ u) j‖ :=
        Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ j : N, ‖v j‖ ^ 2) * Real.sqrt (∑ j : N, ‖(W *ᵥ u) j‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (∑ j : N, ‖v j‖ ^ 2) * Real.sqrt (∑ i : N, ‖u i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hWu (Real.sqrt_nonneg _)
    _ = Real.sqrt (∑ i : N, ‖u i‖ ^ 2) * Real.sqrt (∑ j : N, ‖v j‖ ^ 2) := mul_comm _ _

/-- Pure-state purification difference bound:
`traceNorm (ketMatState Ψ₁ - ketMatState Ψ₂) ≤ hsNorm (Ψ₁ - Ψ₂) * (hsNorm Ψ₁ + hsNorm Ψ₂)`. -/
lemma s8_traceNorm_ketMatState_sub_le (Ψ₁ Ψ₂ : Matrix n n ℂ) :
    traceNorm (ketMatState Ψ₁ - ketMatState Ψ₂) ≤
      hsNorm (Ψ₁ - Ψ₂) * (hsNorm Ψ₁ + hsNorm Ψ₂) := by
  have hdecomp : ketMatState Ψ₁ - ketMatState Ψ₂ =
      vecMulVec (ketMat (Ψ₁ - Ψ₂)) (star (ketMat Ψ₁)) +
      vecMulVec (ketMat Ψ₂) (star (ketMat (Ψ₁ - Ψ₂))) := by
    ext p q
    simp only [ketMatState, vecMulVec_apply, Matrix.sub_apply, Matrix.add_apply,
      Pi.star_apply, ketMat, star_sub]
    ring
  have hnorm_ket : ∀ Z : Matrix n n ℂ, Real.sqrt (∑ p : n × n, ‖ketMat Z p‖ ^ 2) = hsNorm Z := by
    intro Z
    rw [hsNorm, s8_trace_conjTranspose_mul_self_eq, Fintype.sum_prod_type]
    rfl
  rw [hdecomp]
  calc traceNorm (vecMulVec (ketMat (Ψ₁ - Ψ₂)) (star (ketMat Ψ₁)) +
          vecMulVec (ketMat Ψ₂) (star (ketMat (Ψ₁ - Ψ₂))))
      ≤ traceNorm (vecMulVec (ketMat (Ψ₁ - Ψ₂)) (star (ketMat Ψ₁))) +
        traceNorm (vecMulVec (ketMat Ψ₂) (star (ketMat (Ψ₁ - Ψ₂)))) :=
          s8_traceNorm_triangle _ _
    _ ≤ hsNorm (Ψ₁ - Ψ₂) * hsNorm Ψ₁ + hsNorm Ψ₂ * hsNorm (Ψ₁ - Ψ₂) := by
        refine add_le_add ?_ ?_
        · simpa [hnorm_ket] using s8_traceNorm_vecMulVec_le (ketMat (Ψ₁ - Ψ₂)) (ketMat Ψ₁)
        · simpa [hnorm_ket] using s8_traceNorm_vecMulVec_le (ketMat Ψ₂) (ketMat (Ψ₁ - Ψ₂))
    _ = hsNorm (Ψ₁ - Ψ₂) * (hsNorm Ψ₁ + hsNorm Ψ₂) := by ring

/-- Entrywise integral triangle inequality for `traceNorm`. -/
lemma s8_traceNorm_integral_le {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (F : Y → Matrix n n ℂ)
    (hF : ∀ i j : n, Integrable (fun y => F y i j) μ)
    (hF_tn : Integrable (fun y => traceNorm (F y)) μ) :
    traceNorm (Matrix.of fun i j => ∫ y, F y i j ∂μ) ≤ ∫ y, traceNorm (F y) ∂μ := by
  let M : Matrix n n ℂ := Matrix.of fun i j => ∫ y, F y i j ∂μ
  obtain ⟨W, hW, htr⟩ := s8_exists_opNorm_le_one_trace_eq_traceNorm M
  have hint_prod : ∀ i j : n, Integrable (fun y => (F y i j * W j i).re) μ :=
    fun i j => Complex.reCLM.integrable_comp ((hF i j).mul_const (W j i))
  have hint_tr : Integrable (fun y => (F y * W).trace.re) μ := by
    have : (fun y => (F y * W).trace.re) =
        fun y => ∑ i : n, ∑ j : n, (F y i j * W j i).re := by
      funext y; simp [trace, diag_apply, mul_apply, Complex.re_sum]
    rw [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_prod i j
  change traceNorm M ≤ _
  rw [← htr]
  have htr_int' : (M * W).trace.re = ∫ y, (F y * W).trace.re ∂μ := by
    calc (M * W).trace.re
        = ∑ i : n, ∑ j : n, ((∫ y, F y i j ∂μ) * W j i).re := by
            simp [M, trace, diag_apply, mul_apply, Complex.re_sum]
      _ = ∑ i : n, ∑ j : n, ∫ y, (F y i j * W j i).re ∂μ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← integral_mul_const]
            exact (Complex.reCLM.integral_comp_comm ((hF i j).mul_const (W j i))).symm
      _ = ∑ i : n, ∫ y, (∑ j : n, (F y i j * W j i).re) ∂μ :=
            Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hint_prod i j).symm
      _ = ∫ y, (∑ i : n, ∑ j : n, (F y i j * W j i).re) ∂μ :=
            (integral_finsetSum _ fun i _ =>
              integrable_finsetSum _ fun j _ => hint_prod i j).symm
      _ = ∫ y, (F y * W).trace.re ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            simp [trace, diag_apply, mul_apply, Complex.re_sum]
  rw [htr_int']
  refine integral_mono_ae hint_tr hF_tn (Filter.Eventually.of_forall fun y => ?_)
  exact (Complex.re_le_norm _).trans (s8_norm_trace_mul_le_traceNorm (F y) W hW)

/-- Gentle projection bound for unnormalized PSD matrix `M` and Hermitian projector `P`:
`traceNorm (M - P * M * P) ≤ 2 * √(Tr M) * √(Tr((1 - P) M))`. -/
lemma s8_gentle_proj_traceNorm {M P : Matrix n n ℂ}
    (hM : M.PosSemidef) (hP_herm : P.IsHermitian) (hP_idem : P * P = P) :
    traceNorm (M - P * M * P) ≤
      2 * Real.sqrt M.trace.re * Real.sqrt (((1 - P) * M).trace.re) := by
  let Q : Matrix n n ℂ := 1 - P
  have hQ_herm : Q.IsHermitian := isHermitian_one.sub hP_herm
  have hQ_idem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_idem]
    abel
  let R : Matrix n n ℂ := psdSqrt M
  have hR_cfc : R = CFC.sqrt M := p1_sqrt hM
  have hR_herm : R.IsHermitian := by rw [hR_cfc]; exact (CFC.sqrt_nonneg M).posSemidef.isHermitian
  have hR_sq : R * R = M := by rw [hR_cfc]; exact CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hdecomp : M - P * M * P = R * (R * Q) + (Q * R) * (R * P) := by
    calc M - P * M * P = M * (1 - P) + (1 - P) * M * P := by
          simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = R * (R * Q) + (Q * R) * (R * P) := by
          dsimp only [Q]; rw [← hR_sq]; simp [Matrix.mul_assoc]
  have hhsR : hsNorm R = Real.sqrt M.trace.re := by
    unfold hsNorm; rw [hR_herm.eq, hR_sq]
  have hhsRQ : hsNorm (R * Q) = Real.sqrt ((Q * M).trace.re) := by
    unfold hsNorm
    rw [conjTranspose_mul, hQ_herm.eq, hR_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc R R Q,
      hR_sq, trace_mul_comm Q (M * Q), Matrix.mul_assoc M Q Q, hQ_idem, trace_mul_comm M Q]
  have hhsQR : hsNorm (Q * R) = Real.sqrt ((Q * M).trace.re) := by
    rw [← s8_hsNorm_conjTranspose (Q * R), conjTranspose_mul, hR_herm.eq, hQ_herm.eq, hhsRQ]
  have hhsRP : hsNorm (R * P) ≤ Real.sqrt M.trace.re := by
    unfold hsNorm
    apply Real.sqrt_le_sqrt
    rw [conjTranspose_mul, hP_herm.eq, hR_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc R R P,
      hR_sq, trace_mul_comm P (M * P), Matrix.mul_assoc M P P, hP_idem, trace_mul_comm M P]
    have hQM_nonneg : 0 ≤ (Q * M).trace.re := by
      have hQ_psd : Q.PosSemidef := by
        have : Q = Qᴴ * Q := by rw [hQ_herm.eq, hQ_idem]
        rw [this]; exact posSemidef_conjTranspose_mul_self Q
      exact p1_tr_prod_nonneg hQ_psd hM
    have hsum : (P * M).trace.re + (Q * M).trace.re = M.trace.re := by
      dsimp only [Q]
      rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
    linarith
  rw [hdecomp]
  calc traceNorm (R * (R * Q) + (Q * R) * (R * P))
      ≤ traceNorm (R * (R * Q)) + traceNorm ((Q * R) * (R * P)) := s8_traceNorm_triangle _ _
    _ ≤ hsNorm R * hsNorm (R * Q) + hsNorm (Q * R) * hsNorm (R * P) :=
        add_le_add (s8_traceNorm_mul_le_hsNorm R (R * Q))
          (s8_traceNorm_mul_le_hsNorm (Q * R) (R * P))
    _ ≤ Real.sqrt M.trace.re * Real.sqrt ((Q * M).trace.re) +
        Real.sqrt ((Q * M).trace.re) * Real.sqrt M.trace.re := by
        rw [hhsR, hhsRQ, hhsQR]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hhsRP (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt M.trace.re * Real.sqrt ((Q * M).trace.re) := by ring

end HSNormAndTraceNormHelpers

section EntropyAndGibbsHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def s8_ud (U : Matrix n n ℂ) (d : n → ℝ) : Matrix n n ℂ :=
  U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ

lemma s8_spec (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ A = s8_ud U d ∧
      (∀ f : ℝ → ℝ, cfc f A = s8_ud U (fun i => f (d i))) ∧
      vonNeumannEntropy A = ∑ i, Real.negMulLog (d i) := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), hA.eigenvalues,
    Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2,
    Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2, ?_, ?_, ?_⟩
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h; exact h
  · intro f
    have h := hA.cfc_eq f
    rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply] at h; exact h
  · simp [vonNeumannEntropy, hA]

lemma s8_ud_mul {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) (a b : n → ℝ) :
    s8_ud U a * s8_ud U b = s8_ud U (fun i => a i * b i) := by
  have h : s8_ud U a * s8_ud U b =
      U * (diagonal (fun i => ((a i : ℝ) : ℂ)) * ((Uᴴ * U) *
        diagonal (fun i => ((b i : ℝ) : ℂ)))) * Uᴴ := by
    simp only [s8_ud, Matrix.mul_assoc]
  rw [h, h2, Matrix.one_mul, diagonal_mul_diagonal]
  simp only [s8_ud, Complex.ofReal_mul]

lemma s8_ud_add (U : Matrix n n ℂ) (a b : n → ℝ) :
    s8_ud U a + s8_ud U b = s8_ud U (fun i => a i + b i) := by
  simp only [s8_ud, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, Complex.ofReal_add]

lemma s8_ud_smul (U : Matrix n n ℂ) (c : ℝ) (a : n → ℝ) :
    (c : ℂ) • s8_ud U a = s8_ud U (fun i => c * a i) := by
  have h : diagonal (fun i => ((c * a i : ℝ) : ℂ)) =
      (c : ℂ) • diagonal (fun i => ((a i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [s8_ud, s8_ud, h, Matrix.mul_smul, Matrix.smul_mul]

lemma s8_ud_neg (U : Matrix n n ℂ) (a : n → ℝ) :
    -s8_ud U a = s8_ud U (fun i => -a i) := by
  simpa using s8_ud_smul U (-1) a

lemma s8_ud_const {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (c : ℝ) :
    s8_ud U (fun _ => c) = (c : ℂ) • (1 : Matrix n n ℂ) := by
  have h : diagonal (fun _ : n => (c : ℂ)) = (c : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [s8_ud, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]

lemma s8_ud_conjTranspose (U : Matrix n n ℂ) (a : n → ℝ) : (s8_ud U a)ᴴ = s8_ud U a := by
  have h : (diagonal (fun i => ((a i : ℝ) : ℂ)))ᴴ = diagonal (fun i => ((a i : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose]; congr 1; funext i; simp
  rw [s8_ud, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h, Matrix.mul_assoc]

lemma s8_ud_trace {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) (a : n → ℝ) :
    (s8_ud U a).trace = ((∑ i, a i : ℝ) : ℂ) := by
  rw [s8_ud, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul, trace_diagonal,
    Complex.ofReal_sum]

lemma s8_exp_ud {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (d : n → ℝ) :
    NormedSpace.exp (s8_ud U d) = s8_ud U (fun i => Real.exp (d i)) := by
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv h1
  have hu : IsUnit U := ⟨⟨U, Uᴴ, h1, h2⟩, rfl⟩
  have hd : NormedSpace.exp (fun i => ((d i : ℝ) : ℂ)) =
      fun i => ((Real.exp (d i) : ℝ) : ℂ) := by
    funext i
    refine (Pi.coe_exp (𝔸 := fun _ : n => ℂ) (fun i => ((d i : ℝ) : ℂ)) i).trans ?_
    rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  unfold s8_ud
  rw [← hinv, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, hd]

lemma s8_ud_pair (U V : Matrix n n ℂ) (a b : n → ℝ) :
    (s8_ud U a * s8_ud V b).trace.re = ∑ i, ∑ j, ‖(Uᴴ * V) i j‖ ^ 2 * a i * b j := by
  have h : (s8_ud U a * s8_ud V b).trace =
      (diagonal (fun i => ((a i : ℝ) : ℂ)) * (Uᴴ * V) *
        (diagonal (fun i => ((b i : ℝ) : ℂ)) * (Uᴴ * V)ᴴ)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have : s8_ud U a * s8_ud V b = U * (diagonal (fun i => ((a i : ℝ) : ℂ)) * (Uᴴ * V) *
        (diagonal (fun i => ((b i : ℝ) : ℂ)) * Vᴴ)) := by
      simp only [s8_ud, Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, diagonal_mul, conjTranspose_apply]
  have h3 := s8_star_mul_self_c ((Uᴴ * V) i j)
  have h4 : ((a i : ℝ) : ℂ) * (Uᴴ * V) i j * (((b j : ℝ) : ℂ) * star ((Uᴴ * V) i j)) =
      ((‖(Uᴴ * V) i j‖ ^ 2 * a i * b j : ℝ) : ℂ) := by
    calc _ = (star ((Uᴴ * V) i j) * (Uᴴ * V) i j) * ((a i : ℝ) : ℂ) * ((b j : ℝ) : ℂ) := by ring
      _ = _ := by rw [h3, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [h4, Complex.ofReal_re]

lemma s8_row_sum {P : Matrix n n ℂ} (h : P * Pᴴ = 1) (i : n) : ∑ j, ‖P i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ((∑ j, ‖P i j‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, mul_comm, s8_star_mul_self_c]
  exact Complex.ofReal_injective h2

lemma s8_col_sum {P : Matrix n n ℂ} (h : Pᴴ * P = 1) (j : n) : ∑ i, ‖P i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ((∑ i, ‖P i j‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, s8_star_mul_self_c]
  exact Complex.ofReal_injective h2

lemma s8_ud_nonneg_of_psd {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) {d : n → ℝ}
    (h : (s8_ud U d).PosSemidef) (i : n) : 0 ≤ d i := by
  have h3 := h.conjTranspose_mul_mul_same U
  have hun : Uᴴ * s8_ud U d * U = diagonal (fun j => ((d j : ℝ) : ℂ)) := by
    calc Uᴴ * s8_ud U d * U = (Uᴴ * U) * diagonal (fun j => ((d j : ℝ) : ℂ)) * (Uᴴ * U) := by
          simp only [s8_ud, Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  rw [hun] at h3
  have h4 := h3.diag_nonneg (i := i)
  rw [diagonal_apply_eq] at h4
  exact Complex.zero_le_real.mp h4

lemma s8_mulVec_inj_of_left_inv {S R : Matrix n n ℂ} (h : S * R = 1) :
    Function.Injective R.mulVec := by
  intro x y hxy
  have h1 : S *ᵥ (R *ᵥ x) = S *ᵥ (R *ᵥ y) := congrArg (fun v => S *ᵥ v) hxy
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, Matrix.one_mulVec] at h1

lemma s8_ud_pos_of_pd {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) {d : n → ℝ}
    (h : (s8_ud U d).PosDef) (i : n) : 0 < d i := by
  have h3 := h.conjTranspose_mul_mul_same (s8_mulVec_inj_of_left_inv h2)
  have hun : Uᴴ * s8_ud U d * U = diagonal (fun j => ((d j : ℝ) : ℂ)) := by
    calc Uᴴ * s8_ud U d * U = (Uᴴ * U) * diagonal (fun j => ((d j : ℝ) : ℂ)) * (Uᴴ * U) := by
          simp only [s8_ud, Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  rw [hun] at h3
  have h4 := h3.diag_pos (i := i)
  rw [diagonal_apply_eq] at h4
  exact Complex.zero_lt_real.mp h4

lemma s8_ud_psd (U : Matrix n n ℂ) {d : n → ℝ} (h : ∀ i, 0 ≤ d i) :
    (s8_ud U d).PosSemidef :=
  (posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (h i)).mul_mul_conjTranspose_same U

lemma s8_ud_pd {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) {d : n → ℝ} (h : ∀ i, 0 < d i) :
    (s8_ud U d).PosDef := by
  have h3 : (diagonal (fun i => ((d i : ℝ) : ℂ))).PosDef :=
    posDef_diagonal_iff.mpr fun i => Complex.zero_lt_real.mpr (h i)
  have h4 := h3.conjTranspose_mul_mul_same (B := Uᴴ) (s8_mulVec_inj_of_left_inv h1)
  rwa [conjTranspose_conjTranspose] at h4

lemma s8_cfc_ud {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1)
    (d : n → ℝ) (f : ℝ → ℝ) : cfc f (s8_ud U d) = s8_ud U (fun i => f (d i)) := by
  obtain ⟨V, e, hV1, hV2, hA, hf, -⟩ := s8_spec (s8_ud U d) (s8_ud_conjTranspose U d)
  rw [hf f]
  have hc : ∀ x : n → ℝ, Vᴴ * s8_ud V x * U = diagonal (fun i => ((x i : ℝ) : ℂ)) * (Vᴴ * U) := by
    intro x
    calc Vᴴ * s8_ud V x * U = (Vᴴ * V) * (diagonal (fun i => ((x i : ℝ) : ℂ)) * (Vᴴ * U)) := by
          simp only [s8_ud, Matrix.mul_assoc]
      _ = _ := by rw [hV2, Matrix.one_mul]
  have hc' : ∀ x : n → ℝ, Vᴴ * s8_ud U x * U = (Vᴴ * U) * diagonal (fun i => ((x i : ℝ) : ℂ)) := by
    intro x
    calc Vᴴ * s8_ud U x * U = Vᴴ * U * diagonal (fun i => ((x i : ℝ) : ℂ)) * (Uᴴ * U) := by
          simp only [s8_ud, Matrix.mul_assoc]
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
      rw [Complex.ofReal_injective h5, mul_comm]
  have hG : Vᴴ * s8_ud V (fun i => f (e i)) * U = Vᴴ * s8_ud U (fun i => f (d i)) * U := by
    rw [hc, hc', hF]
  have hback : ∀ X : Matrix n n ℂ, V * (Vᴴ * X * U) * Uᴴ = X := by
    intro X
    calc V * (Vᴴ * X * U) * Uᴴ = (V * Vᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hV1, h1, Matrix.one_mul, Matrix.mul_one]
  rw [← hback (s8_ud V fun i => f (e i)), hG, hback]

/-- Finite-dimensional square-root vs relative-entropy inequality (`[GoI, Prop 4.3]`):
`hsNorm (psdSqrt ρ - psdSqrt σ) ^ 2 ≤ quantumRelativeEntropy ρ σ` for states `ρ, σ` with `σ > 0`. -/
lemma s8_hsNorm_psdSqrt_sub_sq_le_relEnt
    {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) (hσ_pd : σ.PosDef) :
    hsNorm (psdSqrt ρ - psdSqrt σ) ^ 2 ≤ quantumRelativeEntropy ρ σ := by
  obtain ⟨U, a, hU1, hU2, hρ_eq, hρ_cfc, -⟩ := s8_spec ρ hρ.1.isHermitian
  obtain ⟨V, b, hV1, hV2, hσ_eq, hσ_cfc, -⟩ := s8_spec σ hσ.1.isHermitian
  have ha : ∀ i, 0 ≤ a i := s8_ud_nonneg_of_psd hU2 (hρ_eq ▸ hρ.1)
  have hb : ∀ j, 0 < b j := s8_ud_pos_of_pd hV2 (hσ_eq ▸ hσ_pd)
  have ha_sum : ∑ i, a i = 1 := by
    have h := hρ.2; rw [hρ_eq, s8_ud_trace hU2] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  have hb_sum : ∑ j, b j = 1 := by
    have h := hσ.2; rw [hσ_eq, s8_ud_trace hV2] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  let P : Matrix n n ℂ := Uᴴ * V
  have hP1 : P * Pᴴ = 1 := by
    dsimp only [P]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hV1, Matrix.mul_one, hU2]
  have hP2 : Pᴴ * P = 1 := by
    dsimp only [P]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hU1, Matrix.mul_one, hV2]
  have hrow : ∀ i, ∑ j, ‖P i j‖ ^ 2 = 1 := s8_row_sum hP1
  have hcol : ∀ j, ∑ i, ‖P i j‖ ^ 2 = 1 := s8_col_sum hP2
  have hsρ : psdSqrt ρ = s8_ud U (fun i => Real.sqrt (a i)) := hρ_cfc Real.sqrt
  have hsσ : psdSqrt σ = s8_ud V (fun j => Real.sqrt (b j)) := hσ_cfc Real.sqrt
  have hsρ_herm : (psdSqrt ρ)ᴴ = psdSqrt ρ := by rw [hsρ, s8_ud_conjTranspose]
  have hsσ_herm : (psdSqrt σ)ᴴ = psdSqrt σ := by rw [hsσ, s8_ud_conjTranspose]
  have hsρ_sq : (psdSqrt ρ * psdSqrt ρ).trace.re = 1 := by
    rw [hsρ, s8_ud_mul hU2, s8_ud_trace hU2, Complex.ofReal_re, ← ha_sum]
    exact Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (ha i)
  have hsσ_sq : (psdSqrt σ * psdSqrt σ).trace.re = 1 := by
    rw [hsσ, s8_ud_mul hV2, s8_ud_trace hV2, Complex.ofReal_re, ← hb_sum]
    exact Finset.sum_congr rfl fun j _ => Real.mul_self_sqrt (hb j).le
  have hlhs : hsNorm (psdSqrt ρ - psdSqrt σ) ^ 2 =
      ∑ i, ∑ j, ‖P i j‖ ^ 2 * (a i - 2 * Real.sqrt (a i) * Real.sqrt (b j) + b j) := by
    rw [s8_hsNorm_sq]
    have hexp : ((psdSqrt ρ - psdSqrt σ)ᴴ * (psdSqrt ρ - psdSqrt σ)).trace.re =
        (psdSqrt ρ * psdSqrt ρ).trace.re + (psdSqrt σ * psdSqrt σ).trace.re -
          2 * (psdSqrt ρ * psdSqrt σ).trace.re := by
      rw [conjTranspose_sub, hsρ_herm, hsσ_herm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        trace_sub, trace_sub, trace_sub, trace_mul_comm (psdSqrt σ) (psdSqrt ρ)]
      simp only [Complex.sub_re]; ring
    rw [hexp, hsρ_sq, hsσ_sq]
    have hpair : (psdSqrt ρ * psdSqrt σ).trace.re =
        ∑ i, ∑ j, ‖P i j‖ ^ 2 * Real.sqrt (a i) * Real.sqrt (b j) := by
      rw [hsρ, hsσ, s8_ud_pair]
    rw [hpair]
    have hsum_a : ∑ i, ∑ j, ‖P i j‖ ^ 2 * a i = 1 := by
      calc ∑ i, ∑ j, ‖P i j‖ ^ 2 * a i = ∑ i, (∑ j, ‖P i j‖ ^ 2) * a i :=
            Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ i, a i := Finset.sum_congr rfl fun i _ => by rw [hrow i, one_mul]
        _ = 1 := ha_sum
    have hsum_b : ∑ i, ∑ j, ‖P i j‖ ^ 2 * b j = 1 := by
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, ‖P i j‖ ^ 2 * b j = ∑ j, (∑ i, ‖P i j‖ ^ 2) * b j :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ j, b j := Finset.sum_congr rfl fun j _ => by rw [hcol j, one_mul]
        _ = 1 := hb_sum
    calc 1 + 1 - 2 * ∑ i, ∑ j, ‖P i j‖ ^ 2 * Real.sqrt (a i) * Real.sqrt (b j)
        = (∑ i, ∑ j, ‖P i j‖ ^ 2 * a i) -
          2 * (∑ i, ∑ j, ‖P i j‖ ^ 2 * Real.sqrt (a i) * Real.sqrt (b j)) +
          (∑ i, ∑ j, ‖P i j‖ ^ 2 * b j) := by rw [hsum_a, hsum_b]; ring
      _ = ∑ i, ∑ j, ‖P i j‖ ^ 2 * (a i - 2 * Real.sqrt (a i) * Real.sqrt (b j) + b j) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hrhs : quantumRelativeEntropy ρ σ =
      ∑ i, ∑ j, ‖P i j‖ ^ 2 * (a i * (Real.log (a i) - Real.log (b j)) - a i + b j) := by
    unfold quantumRelativeEntropy
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    have hself : (ρ * cfc Real.log ρ).trace.re = ∑ i, a i * Real.log (a i) := by
      rw [hρ_cfc Real.log]
      conv_lhs => arg 1; arg 1; rw [hρ_eq]
      rw [s8_ud_mul hU2, s8_ud_trace hU2, Complex.ofReal_re]
    have hcross : (ρ * cfc Real.log σ).trace.re =
        ∑ i, ∑ j, ‖P i j‖ ^ 2 * a i * Real.log (b j) := by
      rw [hσ_cfc Real.log]
      conv_lhs => arg 1; arg 1; rw [hρ_eq]
      rw [s8_ud_pair]
    rw [hself, hcross]
    have hself' : ∑ i, a i * Real.log (a i) =
        ∑ i, ∑ j, ‖P i j‖ ^ 2 * (a i * Real.log (a i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hrow i, one_mul]
    have hsum_a : ∑ i, ∑ j, ‖P i j‖ ^ 2 * a i = 1 := by
      calc ∑ i, ∑ j, ‖P i j‖ ^ 2 * a i = ∑ i, (∑ j, ‖P i j‖ ^ 2) * a i :=
            Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        _ = 1 := by simp_rw [hrow, one_mul]; exact ha_sum
    have hsum_b : ∑ i, ∑ j, ‖P i j‖ ^ 2 * b j = 1 := by
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, ‖P i j‖ ^ 2 * b j = ∑ j, (∑ i, ‖P i j‖ ^ 2) * b j :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = 1 := by simp_rw [hcol, one_mul]; exact hb_sum
    calc (∑ i, a i * Real.log (a i)) - ∑ i, ∑ j, ‖P i j‖ ^ 2 * a i * Real.log (b j)
        = (∑ i, ∑ j, ‖P i j‖ ^ 2 * (a i * Real.log (a i))) -
          (∑ i, ∑ j, ‖P i j‖ ^ 2 * a i * Real.log (b j)) -
          (∑ i, ∑ j, ‖P i j‖ ^ 2 * a i) +
          (∑ i, ∑ j, ‖P i j‖ ^ 2 * b j) := by rw [← hself', hsum_a, hsum_b]; ring
      _ = ∑ i, ∑ j, ‖P i j‖ ^ 2 * (a i * (Real.log (a i) - Real.log (b j)) - a i + b j) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rcases (ha i).eq_or_lt with hai0 | hai_pos
  · rw [← hai0]; simp
  · let t : ℝ := Real.sqrt (a i) / Real.sqrt (b j)
    have hsb_pos : 0 < Real.sqrt (b j) := Real.sqrt_pos.mpr (hb j)
    have hsa_pos : 0 < Real.sqrt (a i) := Real.sqrt_pos.mpr hai_pos
    have ht_pos : 0 < t := div_pos hsa_pos hsb_pos
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * a i by positivity)
    have hprod : 2 * a i * t⁻¹ = 2 * Real.sqrt (a i) * Real.sqrt (b j) := by
      calc 2 * a i * t⁻¹
          = 2 * (Real.sqrt (a i) * Real.sqrt (a i)) * (Real.sqrt (b j) / Real.sqrt (a i)) := by
              rw [Real.mul_self_sqrt hai_pos.le]; dsimp only [t]; rw [inv_div]
        _ = 2 * Real.sqrt (a i) * Real.sqrt (b j) := by
              field_simp [hsa_pos.ne']
    have hlog_t : 2 * Real.log t = Real.log (a i) - Real.log (b j) := by
      dsimp only [t]
      rw [Real.log_div hsa_pos.ne' hsb_pos.ne', Real.log_sqrt hai_pos.le,
        Real.log_sqrt (hb j).le]
      ring
    nlinarith [hmul, hprod, hlog_t]

lemma s8_gibbsPartition_pos [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    0 < gibbsPartition H := by
  obtain ⟨U, E, h1, h2, hA, -, -⟩ := s8_spec H hH
  rw [gibbsPartition, hA, s8_ud_neg, s8_exp_ud h1 h2, s8_ud_trace h2, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma s8_gibbsState_posDef [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (gibbsState H).PosDef := by
  have hZ := s8_gibbsPartition_pos hH
  obtain ⟨U, E, h1, h2, hA, -, -⟩ := s8_spec H hH
  rw [hA] at hZ ⊢
  rw [gibbsState, s8_ud_neg, s8_exp_ud h1 h2, s8_ud_smul]
  exact s8_ud_pd h1 fun _ => mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)

lemma s8_gibbsState_isState [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    IsState (gibbsState H) := by
  have hZ := s8_gibbsPartition_pos hH
  refine ⟨(s8_gibbsState_posDef hH).posSemidef, ?_⟩
  obtain ⟨U, E, h1, h2, hA, -, -⟩ := s8_spec H hH
  rw [hA] at hZ ⊢
  have hZeq : gibbsPartition (s8_ud U E) = ∑ i, Real.exp (-E i) := by
    rw [gibbsPartition, s8_ud_neg, s8_exp_ud h1 h2, s8_ud_trace h2, Complex.ofReal_re]
  rw [gibbsState, s8_ud_neg, s8_exp_ud h1 h2, s8_ud_smul, s8_ud_trace h2,
    ← Finset.mul_sum, ← hZeq, inv_mul_cancel₀ hZ.ne', Complex.ofReal_one]

lemma s8_cfc_log_gibbsState [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    cfc Real.log (gibbsState H) =
      -H - ((Real.log (gibbsPartition H) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have hZ := s8_gibbsPartition_pos hH
  obtain ⟨U, E, h1, h2, hA, -, -⟩ := s8_spec H hH
  have hgs : gibbsState H = s8_ud U (fun i => (gibbsPartition H)⁻¹ * Real.exp (-E i)) := by
    have hexpH : NormedSpace.exp (-H) = s8_ud U (fun i => Real.exp (-E i)) := by
      rw [hA, s8_ud_neg, s8_exp_ud h1 h2]
    unfold gibbsState
    rw [hexpH, s8_ud_smul]
  have hlog : (fun i => Real.log ((gibbsPartition H)⁻¹ * Real.exp (-E i))) =
      fun i => -E i + -Real.log (gibbsPartition H) := by
    funext i
    rw [Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    ring
  rw [hgs, s8_cfc_ud h1 h2, hlog, ← s8_ud_add, ← s8_ud_neg, ← s8_ud_neg, s8_ud_const h1, ← hA,
    sub_eq_add_neg]

lemma s8_relEnt_nonneg {ρ σ : Matrix n n ℂ}
    (hρ : IsState ρ) (hσ : IsState σ) (hσ_pd : σ.PosDef) :
    0 ≤ quantumRelativeEntropy ρ σ :=
  (sq_nonneg _).trans (s8_hsNorm_psdSqrt_sub_sq_le_relEnt hρ hσ hσ_pd)

/-- Gibbs relative-entropy perturbation bound:
`D(gibbsState H₁ ‖ gibbsState H₂) ≤ 2 * opNorm (H₁ - H₂)`. -/
lemma s8_gibbs_relEnt_le [Nonempty n] {H₁ H₂ : Matrix n n ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    quantumRelativeEntropy (gibbsState H₁) (gibbsState H₂) ≤ 2 * opNorm (H₁ - H₂) := by
  let γ₁ := gibbsState H₁
  let γ₂ := gibbsState H₂
  have hγ₁ : IsState γ₁ := s8_gibbsState_isState hH₁
  have hγ₂ : IsState γ₂ := s8_gibbsState_isState hH₂
  have hγ₁_pd : γ₁.PosDef := s8_gibbsState_posDef hH₁
  have h0 : 0 ≤ quantumRelativeEntropy γ₂ γ₁ := s8_relEnt_nonneg hγ₂ hγ₁ hγ₁_pd
  have hsum : quantumRelativeEntropy γ₁ γ₂ + quantumRelativeEntropy γ₂ γ₁ =
      ((γ₂ - γ₁) * (H₁ - H₂)).trace.re := by
    unfold quantumRelativeEntropy
    rw [s8_cfc_log_gibbsState hH₁, s8_cfc_log_gibbsState hH₂]
    have hdiff : (-H₁ - ((Real.log (gibbsPartition H₁) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) -
        (-H₂ - ((Real.log (gibbsPartition H₂) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
        (H₂ - H₁) + ((Real.log (gibbsPartition H₂) - Real.log (gibbsPartition H₁) : ℝ) : ℂ) • 1 := by
      ext i j; simp; ring
    have hdiff2 : (-H₂ - ((Real.log (gibbsPartition H₂) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) -
        (-H₁ - ((Real.log (gibbsPartition H₁) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
        (H₁ - H₂) + ((Real.log (gibbsPartition H₁) - Real.log (gibbsPartition H₂) : ℝ) : ℂ) • 1 := by
      ext i j; simp; ring
    rw [hdiff, hdiff2]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      trace_add, trace_sub, trace_smul, hγ₁.2, hγ₂.2, smul_eq_mul, mul_one,
      Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    ring
  have htr_le : ((γ₂ - γ₁) * (H₁ - H₂)).trace.re ≤ 2 * opNorm (H₁ - H₂) := by
    calc ((γ₂ - γ₁) * (H₁ - H₂)).trace.re
        ≤ ‖((γ₂ - γ₁) * (H₁ - H₂)).trace‖ := Complex.re_le_norm _
      _ ≤ traceNorm ((γ₂ - γ₁) * (H₁ - H₂)) :=
          by simpa using s8_norm_trace_mul_le_traceNorm ((γ₂ - γ₁) * (H₁ - H₂)) 1 s8_opNorm_one_le
      _ ≤ traceNorm (γ₂ - γ₁) * opNorm (H₁ - H₂) := s8_traceNorm_mul_opNorm_right _ _
      _ ≤ (γ₂.trace.re + γ₁.trace.re) * opNorm (H₁ - H₂) :=
          mul_le_mul_of_nonneg_right (s8_traceNorm_sub_posSemidef_le hγ₂.1 hγ₁.1)
            (s8_opNorm_nonneg _)
      _ = 2 * opNorm (H₁ - H₂) := by rw [hγ₁.2, hγ₂.2]; norm_num
  linarith

/-- Trivial upper bound `sepDistP ρ Q ≤ 1` (by testing `σ = 0 ∈ SepConeP`) whenever `ρ ≥ 0`,
`Q ≥ 0`, and `Re Tr(ρ Q) ≤ 1`. -/
lemma s8_sepDistP_le_one_of_trace_le_one {p : ℕ} {α : Fin p → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {ρ Q : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hρ : ρ.PosSemidef) (hQ : Q.PosSemidef) (htr : (ρ * Q).trace.re ≤ 1) :
    sepDistP ρ Q ≤ 1 := by
  let : Nonempty {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ // σ ∈ SepConeP α} :=
    ⟨⟨0, (AddSubmonoid.closure (productPSDP α)).zero_mem⟩⟩
  have hbdd : BddBelow (Set.range fun σ : {σ // σ ∈ SepConeP α} =>
      traceNorm (psdSqrt Q * (ρ - σ.1) * psdSqrt Q)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact s8_traceNorm_nonneg _⟩
  refine (ciInf_le hbdd ⟨0, (AddSubmonoid.closure (productPSDP α)).zero_mem⟩).trans ?_
  rw [sub_zero]
  have hsQ_cfc : psdSqrt Q = CFC.sqrt Q := p1_sqrt hQ
  have hsQ_herm : (psdSqrt Q).IsHermitian := by
    rw [hsQ_cfc]; exact (CFC.sqrt_nonneg Q).posSemidef.isHermitian
  have hsQ_sq : psdSqrt Q * psdSqrt Q = Q := by
    rw [hsQ_cfc]; exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hpsd : (psdSqrt Q * ρ * psdSqrt Q).PosSemidef := by
    have := hρ.mul_mul_conjTranspose_same (psdSqrt Q)
    rwa [hsQ_herm.eq] at this
  rw [s8_traceNorm_posSemidef hpsd, trace_mul_cycle, hsQ_sq, trace_mul_comm Q ρ]
  exact htr

end EntropyAndGibbsHelpers

end MatrixNormAndEntropyHelpers

section LatticeEmbeddingsAndShells

lemma s8_config_nonempty {D d : ℕ} (hd : 2 ≤ d) (S : Finset (Site D)) :
    Nonempty (Config S d) :=
  ⟨fun _ => ⟨0, by omega⟩⟩

lemma s8_pi_config_nonempty {D d p : ℕ} (hd : 2 ≤ d) (S : Fin p → Finset (Site D)) :
    Nonempty (∀ i : Fin p, Config (S i) d) :=
  ⟨fun _ _ => ⟨0, by omega⟩⟩

lemma s8_dep_cfg_eq {D d p : ℕ} {S : Fin p → Finset (Site D)}
    (z : ∀ i, Config (S i) d) {i k : Fin p} (hik : k = i) (v : Site D)
    (hk : v ∈ S k) (hi : v ∈ S i) :
    z k ⟨v, hk⟩ = z i ⟨v, hi⟩ := by
  subst hik; rfl

lemma s8_smul_ud_complex {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (c : ℂ) (a : n → ℝ) :
    c • s8_ud U a = U * diagonal (fun i => c * ((a i : ℝ) : ℂ)) * Uᴴ := by
  have h : diagonal (fun i => c * ((a i : ℝ) : ℂ)) =
      c • diagonal (fun i => ((a i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [s8_ud, h, Matrix.mul_smul, Matrix.smul_mul]

lemma s8_isHermitian_finset_sum {n ι : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.IsHermitian]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Configuration splitting along disjoint subsets `S : Fin p → Finset (Site D)` of `Λ`. -/
noncomputable def s8_cfgSplitEquiv {D d p : ℕ} {Λ : Finset (Site D)}
    (S : Fin p → Finset (Site D)) (hsub : ∀ i, S i ⊆ Λ)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    (∀ i : Fin p, Config (S i) d) × Config (Λ.filter fun v => ∀ i : Fin p, v ∉ S i) d ≃
      Config Λ d where
  toFun ze v :=
    if h : ∃ i : Fin p, v.1 ∈ S i then
      ze.1 (Classical.choose h) ⟨v.1, Classical.choose_spec h⟩
    else
      ze.2 ⟨v.1, Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩
  invFun cfg :=
    (fun i u => cfg ⟨u.1, hsub i u.2⟩,
     fun w => cfg ⟨w.1, (Finset.mem_filter.mp w.2).1⟩)
  left_inv := by
    rintro ⟨z, env⟩
    apply Prod.ext
    · funext i u
      have hex : ∃ k : Fin p, u.1 ∈ S k := ⟨i, u.2⟩
      simp only [dif_pos hex]
      have hki : Classical.choose hex = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) u.2
      exact s8_dep_cfg_eq z hki u.1 (Classical.choose_spec hex) u.2
    · funext w
      have hnot : ¬ ∃ i : Fin p, w.1 ∈ S i := by
        rintro ⟨i, hi⟩
        exact (Finset.mem_filter.mp w.2).2 i hi
      simp only [dif_neg hnot]
  right_inv := by
    intro cfg
    funext v
    by_cases h : ∃ i : Fin p, v.1 ∈ S i <;> simp [h]

def s8_envSitesK {D p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    Finset (Site D) :=
  Λ.filter fun v => ∀ i : Fin p, v ∉ geom.K i

lemma s8_K_sub_Lambda {D p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p) : geom.K i ⊆ Λ :=
  (geom.K_sub i).trans (geom.U_sub i)

lemma s8_K_disj {D p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    Pairwise fun i j => Disjoint (geom.K i) (geom.K j) :=
  fun _ _ hij => (geom.U_disj hij).mono (geom.K_sub _) (geom.K_sub _)

noncomputable def s8_cfgEquivK {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) :
    (∀ i : Fin p, Config (geom.K i) d) × Config (s8_envSitesK geom) d ≃ Config Λ d :=
  s8_cfgSplitEquiv geom.K (s8_K_sub_Lambda geom) (s8_K_disj geom)

noncomputable def s8_cfgEquivU {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) :
    (∀ i : Fin p, Config (geom.U i) d) × Config geom.envSites d ≃ Config Λ d :=
  s8_cfgSplitEquiv geom.U geom.U_sub geom.U_disj

noncomputable def s8_cfgEquivPlus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) :
    (∀ i : Fin p, Config (geom.Uplus i) d) × Config geom.envSitesPlus d ≃ Config Λ d :=
  s8_cfgSplitEquiv geom.Uplus geom.Uplus_sub geom.Uplus_disj

lemma s8_armEmbedK_eq_submatrix {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (Q : Matrix (∀ i : Fin p, Config (geom.K i) d) (∀ i : Fin p, Config (geom.K i) d) ℂ) :
    armEmbedK geom Q =
      (Q ⊗ₖ (1 : Matrix (Config (s8_envSitesK geom) d) (Config (s8_envSitesK geom) d) ℂ)).submatrix
        (s8_cfgEquivK geom).symm (s8_cfgEquivK geom).symm := by
  ext x y
  simp only [armEmbedK, submatrix_apply, kroneckerMap_apply, one_apply]
  have hiff : (∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.K i) → x v = y v) ↔
      ((s8_cfgEquivK geom).symm x).2 = ((s8_cfgEquivK geom).symm y).2 := by
    constructor
    · intro h
      funext w
      exact h ⟨w.1, (Finset.mem_filter.mp w.2).1⟩ (Finset.mem_filter.mp w.2).2
    · intro h v hv
      exact congrFun h ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hv⟩⟩
  by_cases hc : ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.K i) → x v = y v
  · have hc' := hiff.mp hc
    rw [if_pos hc, if_pos hc', mul_one]
    rfl
  · have hc' : ((s8_cfgEquivK geom).symm x).2 ≠ ((s8_cfgEquivK geom).symm y).2 :=
      fun h => hc (hiff.mpr h)
    rw [if_neg hc, if_neg hc', mul_zero]

lemma s8_armEmbed_eq_submatrix {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (Q : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) :
    armEmbed geom Q =
      (Q ⊗ₖ (1 : Matrix (Config geom.envSites d) (Config geom.envSites d) ℂ)).submatrix
        (s8_cfgEquivU geom).symm (s8_cfgEquivU geom).symm := by
  ext x y
  simp only [armEmbed, submatrix_apply, kroneckerMap_apply, one_apply]
  have hiff : (∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.U i) → x v = y v) ↔
      ((s8_cfgEquivU geom).symm x).2 = ((s8_cfgEquivU geom).symm y).2 := by
    constructor
    · intro h
      funext w
      exact h ⟨w.1, (Finset.mem_filter.mp w.2).1⟩ (Finset.mem_filter.mp w.2).2
    · intro h v hv
      exact congrFun h ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hv⟩⟩
  by_cases hc : ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.U i) → x v = y v
  · have hc' := hiff.mp hc
    rw [if_pos hc, if_pos hc', mul_one]
    rfl
  · have hc' : ((s8_cfgEquivU geom).symm x).2 ≠ ((s8_cfgEquivU geom).symm y).2 :=
      fun h => hc (hiff.mpr h)
    rw [if_neg hc, if_neg hc', mul_zero]

lemma s8_armEmbedPlus_eq_submatrix {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (Q : Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d) ℂ) :
    armEmbedPlus geom Q =
      (Q ⊗ₖ (1 : Matrix (Config geom.envSitesPlus d) (Config geom.envSitesPlus d) ℂ)).submatrix
        (s8_cfgEquivPlus geom).symm (s8_cfgEquivPlus geom).symm := by
  ext x y
  simp only [armEmbedPlus, submatrix_apply, kroneckerMap_apply, one_apply]
  have hiff : (∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.Uplus i) → x v = y v) ↔
      ((s8_cfgEquivPlus geom).symm x).2 = ((s8_cfgEquivPlus geom).symm y).2 := by
    constructor
    · intro h
      funext w
      exact h ⟨w.1, (Finset.mem_filter.mp w.2).1⟩ (Finset.mem_filter.mp w.2).2
    · intro h v hv
      exact congrFun h ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hv⟩⟩
  by_cases hc : ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.Uplus i) → x v = y v
  · have hc' := hiff.mp hc
    rw [if_pos hc, if_pos hc', mul_one]
    rfl
  · have hc' : ((s8_cfgEquivPlus geom).symm x).2 ≠ ((s8_cfgEquivPlus geom).symm y).2 :=
      fun h => hc (hiff.mpr h)
    rw [if_neg hc, if_neg hc', mul_zero]

lemma s8_submatrix_kron_one_mul {A E T : Type*}
    [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]
    (e : A × E ≃ T) (X Y : Matrix A A ℂ) :
    ((X ⊗ₖ (1 : Matrix E E ℂ)).submatrix e.symm e.symm) *
      ((Y ⊗ₖ (1 : Matrix E E ℂ)).submatrix e.symm e.symm) =
      ((X * Y) ⊗ₖ (1 : Matrix E E ℂ)).submatrix e.symm e.symm := by
  ext t₁ t₂
  simp only [Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, one_apply]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  calc ∑ a : A, ∑ b : E,
        (X (e.symm t₁).1 a * if (e.symm t₁).2 = b then 1 else 0) *
          (Y a (e.symm t₂).1 * if b = (e.symm t₂).2 then 1 else 0)
      = ∑ a : A, X (e.symm t₁).1 a * Y a (e.symm t₂).1 *
          (if (e.symm t₁).2 = (e.symm t₂).2 then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (e.symm t₁).2]
        · by_cases h : (e.symm t₁).2 = (e.symm t₂).2 <;> simp [h, mul_assoc]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = (∑ a : A, X (e.symm t₁).1 a * Y a (e.symm t₂).1) *
          (if (e.symm t₁).2 = (e.symm t₂).2 then 1 else 0) :=
        (Finset.sum_mul _ _ _).symm

open scoped Matrix.Norms.L2Operator in
lemma s8_algHom_map_exp {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (f : Matrix m m ℂ →ₐ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) :
    f (NormedSpace.exp X) = NormedSpace.exp (f X) := by
  letI : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional X

lemma s8_armEmbedK_zero {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    armEmbedK (d := d) geom 0 = 0 := by
  ext x y; simp [armEmbedK]

lemma s8_armEmbedK_one {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    armEmbedK (d := d) geom 1 = 1 := by
  rw [s8_armEmbedK_eq_submatrix, one_kronecker_one]
  ext x y; simp [submatrix_apply, one_apply]

lemma s8_armEmbedK_add {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (X Y : Matrix (∀ i : Fin p, Config (geom.K i) d) (∀ i : Fin p, Config (geom.K i) d) ℂ) :
    armEmbedK geom (X + Y) = armEmbedK geom X + armEmbedK geom Y := by
  ext x y; simp only [armEmbedK, Matrix.add_apply]; split_ifs <;> simp

lemma s8_armEmbedK_smul {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (c : ℂ) (X : Matrix (∀ i : Fin p, Config (geom.K i) d) (∀ i : Fin p, Config (geom.K i) d) ℂ) :
    armEmbedK geom (c • X) = c • armEmbedK geom X := by
  ext x y; simp only [armEmbedK, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma s8_armEmbedK_finset_sum {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (∀ i : Fin p, Config (geom.K i) d) (∀ i : Fin p, Config (geom.K i) d) ℂ) :
    armEmbedK geom (∑ k ∈ s, f k) = ∑ k ∈ s, armEmbedK geom (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [s8_armEmbedK_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, s8_armEmbedK_add, ih]

lemma s8_armEmbedK_mul {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (X Y : Matrix (∀ i : Fin p, Config (geom.K i) d) (∀ i : Fin p, Config (geom.K i) d) ℂ) :
    armEmbedK geom (X * Y) = armEmbedK geom X * armEmbedK geom Y := by
  rw [s8_armEmbedK_eq_submatrix, s8_armEmbedK_eq_submatrix, s8_armEmbedK_eq_submatrix,
    s8_submatrix_kron_one_mul]

lemma s8_armEmbedK_conjTranspose {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (X : Matrix (∀ i : Fin p, Config (geom.K i) d) (∀ i : Fin p, Config (geom.K i) d) ℂ) :
    (armEmbedK geom X)ᴴ = armEmbedK geom Xᴴ := by
  rw [s8_armEmbedK_eq_submatrix, s8_armEmbedK_eq_submatrix, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_one]

noncomputable def s8_armEmbedKAlgHom {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) :
    Matrix (∀ i : Fin p, Config (geom.K i) d) (∀ i : Fin p, Config (geom.K i) d) ℂ →ₐ[ℂ]
      Matrix (Config Λ d) (Config Λ d) ℂ where
  toFun := armEmbedK geom
  map_one' := s8_armEmbedK_one geom
  map_mul' := s8_armEmbedK_mul geom
  map_zero' := s8_armEmbedK_zero geom
  map_add' := s8_armEmbedK_add geom
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      s8_armEmbedK_smul, s8_armEmbedK_one]

lemma s8_armEmbedK_exp {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (X : Matrix (∀ i : Fin p, Config (geom.K i) d) (∀ i : Fin p, Config (geom.K i) d) ℂ) :
    NormedSpace.exp (armEmbedK geom X) = armEmbedK geom (NormedSpace.exp X) :=
  (s8_algHom_map_exp (s8_armEmbedKAlgHom geom) X).symm

lemma s8_armEmbed_zero {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    armEmbed (d := d) geom 0 = 0 := by
  ext x y; simp [armEmbed]

lemma s8_armEmbed_one {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    armEmbed (d := d) geom 1 = 1 := by
  rw [s8_armEmbed_eq_submatrix, one_kronecker_one]
  ext x y; simp [submatrix_apply, one_apply]

lemma s8_armEmbed_add {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (X Y : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) :
    armEmbed geom (X + Y) = armEmbed geom X + armEmbed geom Y := by
  ext x y; simp only [armEmbed, Matrix.add_apply]; split_ifs <;> simp

lemma s8_armEmbed_sub {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (X Y : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) :
    armEmbed geom (X - Y) = armEmbed geom X - armEmbed geom Y := by
  ext x y; simp only [armEmbed, Matrix.sub_apply]; split_ifs <;> simp

lemma s8_armEmbed_smul {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (c : ℂ) (X : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) :
    armEmbed geom (c • X) = c • armEmbed geom X := by
  ext x y; simp only [armEmbed, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma s8_armEmbed_finset_sum {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) :
    armEmbed geom (∑ k ∈ s, f k) = ∑ k ∈ s, armEmbed geom (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [s8_armEmbed_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, s8_armEmbed_add, ih]

lemma s8_armEmbed_mul {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (X Y : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) :
    armEmbed geom (X * Y) = armEmbed geom X * armEmbed geom Y := by
  rw [s8_armEmbed_eq_submatrix, s8_armEmbed_eq_submatrix, s8_armEmbed_eq_submatrix,
    s8_submatrix_kron_one_mul]

lemma s8_armEmbed_conjTranspose {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (X : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) :
    (armEmbed geom X)ᴴ = armEmbed geom Xᴴ := by
  rw [s8_armEmbed_eq_submatrix, s8_armEmbed_eq_submatrix, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_one]

lemma s8_armEmbed_inj {D d p : ℕ} {Λ : Finset (Site D)}
    (hd : 2 ≤ d) (geom : ArmGeometry Λ p) :
    Function.Injective (armEmbed (d := d) geom) := by
  intro X Y hXY
  have ⟨env₀⟩ := s8_config_nonempty hd geom.envSites
  ext z₁ z₂
  have h1 := congrFun (congrFun hXY (s8_cfgEquivU geom (z₁, env₀)))
    (s8_cfgEquivU geom (z₂, env₀))
  rw [s8_armEmbed_eq_submatrix, s8_armEmbed_eq_submatrix] at h1
  simpa [submatrix_apply, kroneckerMap_apply] using h1

lemma s8_armEmbed_diagonal {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (f : (∀ i : Fin p, Config (geom.U i) d) → ℂ) :
    armEmbed geom (diagonal f) =
      diagonal (fun x : Config Λ d => f ((s8_cfgEquivU geom).symm x).1) := by
  rw [s8_armEmbed_eq_submatrix]
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, diagonal_apply, one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpair : (s8_cfgEquivU geom).symm x ≠ (s8_cfgEquivU geom).symm y :=
      fun h => hxy ((s8_cfgEquivU geom).symm.injective h)
    by_cases h1 : ((s8_cfgEquivU geom).symm x).1 = ((s8_cfgEquivU geom).symm y).1
    · have h2 : ((s8_cfgEquivU geom).symm x).2 ≠ ((s8_cfgEquivU geom).symm y).2 :=
        fun h2 => hpair (Prod.ext h1 h2)
      simp [hxy, h1, h2]
    · simp [hxy, h1]

lemma s8_armEmbed_exp_smul_herm {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    {H_U : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ}
    (hH : H_U.IsHermitian) (c : ℂ) :
    NormedSpace.exp (armEmbed geom (c • H_U)) = armEmbed geom (NormedSpace.exp (c • H_U)) := by
  obtain ⟨U, lam, hU1, hU2, hspec, -, -⟩ := s8_spec H_U hH
  have hinvU : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU1
  have huU : IsUnit U := ⟨⟨U, Uᴴ, hU1, hU2⟩, rfl⟩
  have hcH : c • H_U = U * diagonal (fun z => c * ((lam z : ℝ) : ℂ)) * U⁻¹ := by
    rw [hinvU, hspec, s8_smul_ud_complex]
  let U_emb := armEmbed geom U
  have hUe1 : U_emb * U_embᴴ = 1 := by
    dsimp only [U_emb]; rw [s8_armEmbed_conjTranspose, ← s8_armEmbed_mul, hU1, s8_armEmbed_one]
  have hUe2 : U_embᴴ * U_emb = 1 := by
    dsimp only [U_emb]; rw [s8_armEmbed_conjTranspose, ← s8_armEmbed_mul, hU2, s8_armEmbed_one]
  have hinvUe : U_emb⁻¹ = U_embᴴ := Matrix.inv_eq_right_inv hUe1
  have huUe : IsUnit U_emb := ⟨⟨U_emb, U_embᴴ, hUe1, hUe2⟩, rfl⟩
  have hlhs_arg : armEmbed geom (c • H_U) =
      U_emb * armEmbed geom (diagonal (fun z => c * ((lam z : ℝ) : ℂ))) * U_emb⁻¹ := by
    rw [hcH, hinvU, hinvUe, s8_armEmbed_mul, s8_armEmbed_mul, s8_armEmbed_conjTranspose]
  rw [hlhs_arg, Matrix.exp_conj _ _ huUe, hcH, Matrix.exp_conj _ _ huU, hinvU, hinvUe,
    s8_armEmbed_mul, s8_armEmbed_mul, s8_armEmbed_conjTranspose]
  congr 2
  rw [s8_armEmbed_diagonal, Matrix.exp_diagonal, Matrix.exp_diagonal, s8_armEmbed_diagonal]
  congr 1; funext x
  simp [Pi.coe_exp]

lemma s8_armEmbedPlus_zero {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    armEmbedPlus (d := d) geom 0 = 0 := by
  ext x y; simp [armEmbedPlus]

lemma s8_armEmbedPlus_one {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) :
    armEmbedPlus (d := d) geom 1 = 1 := by
  rw [s8_armEmbedPlus_eq_submatrix, one_kronecker_one]
  ext x y; simp [submatrix_apply, one_apply]

lemma s8_armEmbedPlus_add {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (X Y : Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
                  (∀ i : Fin p, Config (geom.Uplus i) d) ℂ) :
    armEmbedPlus geom (X + Y) = armEmbedPlus geom X + armEmbedPlus geom Y := by
  ext x y; simp only [armEmbedPlus, Matrix.add_apply]; split_ifs <;> simp

lemma s8_armEmbedPlus_smul {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (c : ℂ) (X : Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
                        (∀ i : Fin p, Config (geom.Uplus i) d) ℂ) :
    armEmbedPlus geom (c • X) = c • armEmbedPlus geom X := by
  ext x y; simp only [armEmbedPlus, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma s8_armEmbedPlus_finset_sum {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
                    (∀ i : Fin p, Config (geom.Uplus i) d) ℂ) :
    armEmbedPlus geom (∑ k ∈ s, f k) = ∑ k ∈ s, armEmbedPlus geom (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [s8_armEmbedPlus_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, s8_armEmbedPlus_add, ih]

lemma s8_armEmbedPlus_mul {D d p : ℕ} {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (X Y : Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
                  (∀ i : Fin p, Config (geom.Uplus i) d) ℂ) :
    armEmbedPlus geom (X * Y) = armEmbedPlus geom X * armEmbedPlus geom Y := by
  rw [s8_armEmbedPlus_eq_submatrix, s8_armEmbedPlus_eq_submatrix, s8_armEmbedPlus_eq_submatrix,
    s8_submatrix_kron_one_mul]

lemma s8_armEmbedPlus_conjTranspose {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (X : Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d) ℂ) :
    (armEmbedPlus geom X)ᴴ = armEmbedPlus geom Xᴴ := by
  rw [s8_armEmbedPlus_eq_submatrix, s8_armEmbedPlus_eq_submatrix, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_one]

lemma s8_armEmbedPlus_inj {D d p : ℕ} {Λ : Finset (Site D)}
    (hd : 2 ≤ d) (geom : ArmGeometry Λ p) :
    Function.Injective (armEmbedPlus (d := d) geom) := by
  intro X Y hXY
  have ⟨env₀⟩ := s8_config_nonempty hd geom.envSitesPlus
  ext z₁ z₂
  have h1 := congrFun (congrFun hXY (s8_cfgEquivPlus geom (z₁, env₀)))
    (s8_cfgEquivPlus geom (z₂, env₀))
  rw [s8_armEmbedPlus_eq_submatrix, s8_armEmbedPlus_eq_submatrix] at h1
  simpa [submatrix_apply, kroneckerMap_apply] using h1

lemma s8_armEmbedPlus_diagonal {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (f : (∀ i : Fin p, Config (geom.Uplus i) d) → ℂ) :
    armEmbedPlus geom (diagonal f) =
      diagonal (fun x : Config Λ d => f ((s8_cfgEquivPlus geom).symm x).1) := by
  rw [s8_armEmbedPlus_eq_submatrix]
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, diagonal_apply, one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpair : (s8_cfgEquivPlus geom).symm x ≠ (s8_cfgEquivPlus geom).symm y :=
      fun h => hxy ((s8_cfgEquivPlus geom).symm.injective h)
    by_cases h1 : ((s8_cfgEquivPlus geom).symm x).1 = ((s8_cfgEquivPlus geom).symm y).1
    · have h2 : ((s8_cfgEquivPlus geom).symm x).2 ≠ ((s8_cfgEquivPlus geom).symm y).2 :=
        fun h2 => hpair (Prod.ext h1 h2)
      simp [hxy, h1, h2]
    · simp [hxy, h1]

lemma s8_armEmbedPlus_exp_smul_herm {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    {H_P : Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
                  (∀ i : Fin p, Config (geom.Uplus i) d) ℂ}
    (hH : H_P.IsHermitian) (c : ℂ) :
    NormedSpace.exp (armEmbedPlus geom (c • H_P)) =
      armEmbedPlus geom (NormedSpace.exp (c • H_P)) := by
  obtain ⟨U, lam, hU1, hU2, hspec, -, -⟩ := s8_spec H_P hH
  have hinvU : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU1
  have huU : IsUnit U := ⟨⟨U, Uᴴ, hU1, hU2⟩, rfl⟩
  have hcH : c • H_P = U * diagonal (fun z => c * ((lam z : ℝ) : ℂ)) * U⁻¹ := by
    rw [hinvU, hspec, s8_smul_ud_complex]
  let U_emb := armEmbedPlus geom U
  have hUe1 : U_emb * U_embᴴ = 1 := by
    dsimp only [U_emb]
    rw [s8_armEmbedPlus_conjTranspose, ← s8_armEmbedPlus_mul, hU1, s8_armEmbedPlus_one]
  have hUe2 : U_embᴴ * U_emb = 1 := by
    dsimp only [U_emb]
    rw [s8_armEmbedPlus_conjTranspose, ← s8_armEmbedPlus_mul, hU2, s8_armEmbedPlus_one]
  have hinvUe : U_emb⁻¹ = U_embᴴ := Matrix.inv_eq_right_inv hUe1
  have huUe : IsUnit U_emb := ⟨⟨U_emb, U_embᴴ, hUe1, hUe2⟩, rfl⟩
  have hlhs_arg : armEmbedPlus geom (c • H_P) =
      U_emb * armEmbedPlus geom (diagonal (fun z => c * ((lam z : ℝ) : ℂ))) * U_emb⁻¹ := by
    rw [hcH, hinvU, hinvUe, s8_armEmbedPlus_mul, s8_armEmbedPlus_mul,
      s8_armEmbedPlus_conjTranspose]
  rw [hlhs_arg, Matrix.exp_conj _ _ huUe, hcH, Matrix.exp_conj _ _ huU, hinvU, hinvUe,
    s8_armEmbedPlus_mul, s8_armEmbedPlus_mul, s8_armEmbedPlus_conjTranspose]
  congr 2
  rw [s8_armEmbedPlus_diagonal, Matrix.exp_diagonal, Matrix.exp_diagonal, s8_armEmbedPlus_diagonal]
  congr 1; funext x
  simp [Pi.coe_exp]

lemma s8_armEmbedPlus_opNorm_le {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (Q : Matrix (∀ i : Fin p, Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d) ℂ) :
    opNorm (armEmbedPlus geom Q) ≤ opNorm Q := by
  rw [s8_armEmbedPlus_eq_submatrix, s8_opNorm_submatrix_equiv]
  exact s8_opNorm_kron_one Q

/-- Properties of `armMarginal`. -/
lemma s8_armMarginal_apply {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (ρ : Matrix (Config Λ d) (Config Λ d) ℂ)
    (z₁ z₂ : ∀ i : Fin p, Config (geom.U i) d) :
    armMarginal geom ρ z₁ z₂ =
      ∑ env : Config geom.envSites d,
        ρ (s8_cfgEquivU geom (z₁, env)) (s8_cfgEquivU geom (z₂, env)) :=
  rfl

lemma s8_armMarginal_posSemidef {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {ρ : Matrix (Config Λ d) (Config Λ d) ℂ} (hρ : ρ.PosSemidef) :
    (armMarginal geom ρ).PosSemidef := by
  have heq : armMarginal geom ρ =
      ∑ env : Config geom.envSites d,
        ρ.submatrix (fun z => s8_cfgEquivU geom (z, env))
          (fun z => s8_cfgEquivU geom (z, env)) := by
    ext z₁ z₂; simp [s8_armMarginal_apply, Matrix.sum_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun env _ => hρ.submatrix _

lemma s8_armMarginal_trace {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (ρ : Matrix (Config Λ d) (Config Λ d) ℂ) :
    (armMarginal geom ρ).trace = ρ.trace := by
  unfold trace
  rw [← (s8_cfgEquivU geom).sum_comp, Fintype.sum_prod_type]
  rfl

lemma s8_armMarginal_traceNorm_le {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    traceNorm (armMarginal geom X) ≤ traceNorm X := by
  have hM : (Matrix.of fun z₁ z₂ =>
      ∑ env : Config geom.envSites d,
        X (s8_cfgEquivU geom (z₁, env)) (s8_cfgEquivU geom (z₂, env))) = armMarginal geom X := by
    ext z₁ z₂; rfl
  rw [← hM]
  exact s8_traceNorm_mg_le (s8_cfgEquivU geom) X

lemma s8_armMarginal_armEmbed_mul {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (L : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ)
    (ρ : Matrix (Config Λ d) (Config Λ d) ℂ) :
    armMarginal geom (armEmbed geom L * ρ) = L * armMarginal geom ρ := by
  ext z₁ z₂
  rw [s8_armMarginal_apply, s8_armEmbed_eq_submatrix]
  simp only [Matrix.mul_apply, s8_armMarginal_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun env _ => ?_
  rw [← (s8_cfgEquivU geom).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single env]
  · simp [submatrix_apply, kroneckerMap_apply]
  · intro env' _ henv'
    simp [submatrix_apply, kroneckerMap_apply, one_apply, Ne.symm henv']
  · intro h; exact absurd (Finset.mem_univ env) h

lemma s8_armMarginal_mul_armEmbed {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (ρ : Matrix (Config Λ d) (Config Λ d) ℂ)
    (R : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ) :
    armMarginal geom (ρ * armEmbed geom R) = armMarginal geom ρ * R := by
  ext z₁ z₂
  rw [s8_armMarginal_apply, s8_armEmbed_eq_submatrix]
  simp only [Matrix.mul_apply, s8_armMarginal_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun env _ => ?_
  rw [← (s8_cfgEquivU geom).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single env]
  · simp [submatrix_apply, kroneckerMap_apply]
  · intro env' _ henv'
    simp [submatrix_apply, kroneckerMap_apply, one_apply, henv']
  · intro h; exact absurd (Finset.mem_univ env) h

lemma s8_armMarginal_add {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (X Y : Matrix (Config Λ d) (Config Λ d) ℂ) :
    armMarginal geom (X + Y) = armMarginal geom X + armMarginal geom Y := by
  ext z₁ z₂; simp [armMarginal, Finset.sum_add_distrib]

lemma s8_armMarginal_sub {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (X Y : Matrix (Config Λ d) (Config Λ d) ℂ) :
    armMarginal geom (X - Y) = armMarginal geom X - armMarginal geom Y := by
  ext z₁ z₂; simp [armMarginal, Finset.sum_sub_distrib]

lemma s8_armMarginal_finset_sum {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Config Λ d) (Config Λ d) ℂ) :
    armMarginal geom (∑ k ∈ s, f k) = ∑ k ∈ s, armMarginal geom (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext z₁ z₂; simp [armMarginal]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, s8_armMarginal_add, ih]

/-- Embedding an operator on `U_i` into `Uplus_i` (`U_i ⊆ Uplus_i`). -/
def s8_embedUtoUplus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (M : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ) :
    Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ :=
  fun x y =>
    if ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.U i → x v = y v then
      M (fun u => x ⟨u.1, geom.U_sub_plus i u.2⟩) (fun u => y ⟨u.1, geom.U_sub_plus i u.2⟩)
    else 0

noncomputable def s8_armSplitUplus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p) :
    Config (geom.U i) d × Config (geom.Uplus i \ geom.U i) d ≃ Config (geom.Uplus i) d where
  toFun ub v :=
    if hv : v.1 ∈ geom.U i then ub.1 ⟨v.1, hv⟩
    else ub.2 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
  invFun cfg :=
    (fun u => cfg ⟨u.1, geom.U_sub_plus i u.2⟩,
     fun w => cfg ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩)
  left_inv := by
    rintro ⟨u, b⟩
    apply Prod.ext
    · funext x; simp [x.2]
    · funext w; simp [(Finset.mem_sdiff.mp w.2).2]
  right_inv := by
    intro cfg; funext v; by_cases hv : v.1 ∈ geom.U i <;> simp [hv]

lemma s8_embedUtoUplus_eq_submatrix {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (M : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ) :
    s8_embedUtoUplus geom i M =
      (M ⊗ₖ (1 : Matrix (Config (geom.Uplus i \ geom.U i) d)
                        (Config (geom.Uplus i \ geom.U i) d) ℂ)).submatrix
        (s8_armSplitUplus geom i).symm (s8_armSplitUplus geom i).symm := by
  ext x y
  simp only [s8_embedUtoUplus, submatrix_apply, kroneckerMap_apply, one_apply]
  have hiff : (∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.U i → x v = y v) ↔
      ((s8_armSplitUplus geom i).symm x).2 = ((s8_armSplitUplus geom i).symm y).2 := by
    constructor
    · intro h; funext w
      exact h ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩ (Finset.mem_sdiff.mp w.2).2
    · intro h v hv
      exact congrFun h ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
  by_cases hc : ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.U i → x v = y v
  · have hc' := hiff.mp hc
    rw [if_pos hc, if_pos hc', mul_one]
    rfl
  · have hc' : ((s8_armSplitUplus geom i).symm x).2 ≠ ((s8_armSplitUplus geom i).symm y).2 :=
      fun h => hc (hiff.mpr h)
    rw [if_neg hc, if_neg hc', mul_zero]

lemma s8_embedUtoUplus_one {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p) :
    s8_embedUtoUplus (d := d) geom i 1 = 1 := by
  rw [s8_embedUtoUplus_eq_submatrix, one_kronecker_one]
  ext x y; simp [submatrix_apply, one_apply]

lemma s8_embedUtoUplus_mul {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (X Y : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ) :
    s8_embedUtoUplus geom i (X * Y) = s8_embedUtoUplus geom i X * s8_embedUtoUplus geom i Y := by
  rw [s8_embedUtoUplus_eq_submatrix, s8_embedUtoUplus_eq_submatrix, s8_embedUtoUplus_eq_submatrix,
    s8_submatrix_kron_one_mul]

lemma s8_embedUtoUplus_conjTranspose {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (X : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ) :
    (s8_embedUtoUplus geom i X)ᴴ = s8_embedUtoUplus geom i Xᴴ := by
  rw [s8_embedUtoUplus_eq_submatrix, s8_embedUtoUplus_eq_submatrix, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_one]

lemma s8_armEmbed_kronPi_eq_armEmbedPlus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (M : ∀ i : Fin p, Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ) :
    armEmbed geom (kronPi M) =
      armEmbedPlus geom (kronPi (fun i => s8_embedUtoUplus geom i (M i))) := by
  ext x y
  simp only [armEmbed, armEmbedPlus, kronPi, s8_embedUtoUplus]
  have hiff :
      (∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.U i) → x v = y v) ↔
      ((∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.Uplus i) → x v = y v) ∧
       (∀ i : Fin p, ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.U i →
          x ⟨v.1, geom.Uplus_sub i v.2⟩ = y ⟨v.1, geom.Uplus_sub i v.2⟩)) := by
    constructor
    · intro h
      refine ⟨fun v hv => h v (fun i hi => hv i (geom.U_sub_plus i hi)), fun i v hv => ?_⟩
      refine h ⟨v.1, geom.Uplus_sub i v.2⟩ (fun j hj => ?_)
      by_cases hij : j = i
      · subst hij; exact hv hj
      · exact Finset.disjoint_left.mp (geom.Uplus_disj hij) (geom.U_sub_plus j hj) v.2
    · rintro ⟨h1, h2⟩ v hv
      by_cases hex : ∃ i : Fin p, v.1 ∈ geom.Uplus i
      · obtain ⟨i, hi⟩ := hex
        exact h2 i ⟨v.1, hi⟩ (hv i)
      · push Not at hex
        exact h1 v hex
  by_cases hc : ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.U i) → x v = y v
  · obtain ⟨h1, h2⟩ := hiff.mp hc
    rw [if_pos hc, if_pos h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [if_pos (h2 i)]
  · rw [if_neg hc]
    by_cases h1 : ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.Uplus i) → x v = y v
    · rw [if_pos h1]
      have hnot2 : ¬ ∀ i : Fin p, ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.U i →
          x ⟨v.1, geom.Uplus_sub i v.2⟩ = y ⟨v.1, geom.Uplus_sub i v.2⟩ :=
        fun h2 => hc (hiff.mpr ⟨h1, h2⟩)
      push Not at hnot2
      obtain ⟨i, hi⟩ := hnot2
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hi' : ¬ ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.U i →
          x ⟨v.1, geom.Uplus_sub i v.2⟩ = y ⟨v.1, geom.Uplus_sub i v.2⟩ := by
        push Not; exact hi
      rw [if_neg hi']
    · rw [if_neg h1]

/-- Embedding an operator on `K_i` into `Uplus_i` (`K_i ⊆ Uplus_i`). -/
def s8_embedKtoUplus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (M : Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ) :
    Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ :=
  fun x y =>
    if ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.K i → x v = y v then
      M (fun u => x ⟨u.1, geom.U_sub_plus i (geom.K_sub i u.2)⟩)
        (fun u => y ⟨u.1, geom.U_sub_plus i (geom.K_sub i u.2)⟩)
    else 0

noncomputable def s8_armSplitKplus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p) :
    Config (geom.K i) d × Config (geom.Uplus i \ geom.K i) d ≃ Config (geom.Uplus i) d where
  toFun ub v :=
    if hv : v.1 ∈ geom.K i then ub.1 ⟨v.1, hv⟩
    else ub.2 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
  invFun cfg :=
    (fun u => cfg ⟨u.1, geom.U_sub_plus i (geom.K_sub i u.2)⟩,
     fun w => cfg ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩)
  left_inv := by
    rintro ⟨u, b⟩
    apply Prod.ext
    · funext x; simp [x.2]
    · funext w; simp [(Finset.mem_sdiff.mp w.2).2]
  right_inv := by
    intro cfg; funext v; by_cases hv : v.1 ∈ geom.K i <;> simp [hv]

lemma s8_embedKtoUplus_eq_submatrix {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (M : Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ) :
    s8_embedKtoUplus geom i M =
      (M ⊗ₖ (1 : Matrix (Config (geom.Uplus i \ geom.K i) d)
                        (Config (geom.Uplus i \ geom.K i) d) ℂ)).submatrix
        (s8_armSplitKplus geom i).symm (s8_armSplitKplus geom i).symm := by
  ext x y
  simp only [s8_embedKtoUplus, submatrix_apply, kroneckerMap_apply, one_apply]
  have hiff : (∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.K i → x v = y v) ↔
      ((s8_armSplitKplus geom i).symm x).2 = ((s8_armSplitKplus geom i).symm y).2 := by
    constructor
    · intro h; funext w
      exact h ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩ (Finset.mem_sdiff.mp w.2).2
    · intro h v hv
      exact congrFun h ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
  by_cases hc : ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.K i → x v = y v
  · have hc' := hiff.mp hc
    rw [if_pos hc, if_pos hc', mul_one]
    rfl
  · have hc' : ((s8_armSplitKplus geom i).symm x).2 ≠ ((s8_armSplitKplus geom i).symm y).2 :=
      fun h => hc (hiff.mpr h)
    rw [if_neg hc, if_neg hc', mul_zero]

lemma s8_embedKtoUplus_one {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p) :
    s8_embedKtoUplus (d := d) geom i 1 = 1 := by
  rw [s8_embedKtoUplus_eq_submatrix, one_kronecker_one]
  ext x y; simp [submatrix_apply, one_apply]

lemma s8_embedKtoUplus_mul {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (X Y : Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ) :
    s8_embedKtoUplus geom i (X * Y) = s8_embedKtoUplus geom i X * s8_embedKtoUplus geom i Y := by
  rw [s8_embedKtoUplus_eq_submatrix, s8_embedKtoUplus_eq_submatrix, s8_embedKtoUplus_eq_submatrix,
    s8_submatrix_kron_one_mul]

lemma s8_embedKtoUplus_conjTranspose {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    (X : Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ) :
    (s8_embedKtoUplus geom i X)ᴴ = s8_embedKtoUplus geom i Xᴴ := by
  rw [s8_embedKtoUplus_eq_submatrix, s8_embedKtoUplus_eq_submatrix, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_one]

lemma s8_armEmbedK_kronPi_eq_armEmbedPlus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (M : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ) :
    armEmbedK geom (kronPi M) =
      armEmbedPlus geom (kronPi (fun i => s8_embedKtoUplus geom i (M i))) := by
  ext x y
  simp only [armEmbedK, armEmbedPlus, kronPi, s8_embedKtoUplus]
  have hiff :
      (∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.K i) → x v = y v) ↔
      ((∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.Uplus i) → x v = y v) ∧
       (∀ i : Fin p, ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.K i →
          x ⟨v.1, geom.Uplus_sub i v.2⟩ = y ⟨v.1, geom.Uplus_sub i v.2⟩)) := by
    constructor
    · intro h
      refine ⟨fun v hv => h v (fun i hi => hv i (geom.U_sub_plus i (geom.K_sub i hi))),
        fun i v hv => ?_⟩
      refine h ⟨v.1, geom.Uplus_sub i v.2⟩ (fun j hj => ?_)
      by_cases hij : j = i
      · subst hij; exact hv hj
      · exact Finset.disjoint_left.mp (geom.Uplus_disj hij)
          (geom.U_sub_plus j (geom.K_sub j hj)) v.2
    · rintro ⟨h1, h2⟩ v hv
      by_cases hex : ∃ i : Fin p, v.1 ∈ geom.Uplus i
      · obtain ⟨i, hi⟩ := hex
        exact h2 i ⟨v.1, hi⟩ (hv i)
      · push Not at hex
        exact h1 v hex
  by_cases hc : ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.K i) → x v = y v
  · obtain ⟨h1, h2⟩ := hiff.mp hc
    rw [if_pos hc, if_pos h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [if_pos (h2 i)]
  · rw [if_neg hc]
    by_cases h1 : ∀ v : {v : Site D // v ∈ Λ}, (∀ i : Fin p, v.1 ∉ geom.Uplus i) → x v = y v
    · rw [if_pos h1]
      have hnot2 : ¬ ∀ i : Fin p, ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.K i →
          x ⟨v.1, geom.Uplus_sub i v.2⟩ = y ⟨v.1, geom.Uplus_sub i v.2⟩ :=
        fun h2 => hc (hiff.mpr ⟨h1, h2⟩)
      push Not at hnot2
      obtain ⟨i, hi⟩ := hnot2
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hi' : ¬ ∀ v : {v : Site D // v ∈ geom.Uplus i}, v.1 ∉ geom.K i →
          x ⟨v.1, geom.Uplus_sub i v.2⟩ = y ⟨v.1, geom.Uplus_sub i v.2⟩ := by
        push Not; exact hi
      rw [if_neg hi']
    · rw [if_neg h1]

/-- Doubled-arm enlarged equivalence and properties of `doubledArmMarginalPlus`. -/
noncomputable def s8_doubledEquivPlus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) :
    (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ×
      (Config geom.envSitesPlus d × Config geom.envSitesPlus d) ≃
      Config Λ d × Config Λ d where
  toFun ze :=
    (s8_cfgEquivPlus geom (fun i => (ze.1 i).1, ze.2.1),
     s8_cfgEquivPlus geom (fun i => (ze.1 i).2, ze.2.2))
  invFun pq :=
    (fun i => (((s8_cfgEquivPlus geom).symm pq.1).1 i, ((s8_cfgEquivPlus geom).symm pq.2).1 i),
     (((s8_cfgEquivPlus geom).symm pq.1).2, ((s8_cfgEquivPlus geom).symm pq.2).2))
  left_inv := by
    rintro ⟨z, e₁, e₂⟩
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨p₁, p₂⟩
    have h1 : (fun i => (((s8_cfgEquivPlus geom).symm p₁).1 i), ((s8_cfgEquivPlus geom).symm p₁).2) =
        (s8_cfgEquivPlus geom).symm p₁ := Prod.mk.eta
    have h2 : (fun i => (((s8_cfgEquivPlus geom).symm p₂).1 i), ((s8_cfgEquivPlus geom).symm p₂).2) =
        (s8_cfgEquivPlus geom).symm p₂ := Prod.mk.eta
    simp only [h1, h2, Equiv.apply_symm_apply]

lemma s8_doubledArmMarginalPlus_apply {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (Ψ : Matrix (Config Λ d) (Config Λ d) ℂ)
    (x y : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) :
    doubledArmMarginalPlus geom Ψ x y =
      ∑ e : Config geom.envSitesPlus d × Config geom.envSitesPlus d,
        ketMatState Ψ (s8_doubledEquivPlus geom (x, e)) (s8_doubledEquivPlus geom (y, e)) := by
  rw [Fintype.sum_prod_type]
  rfl

lemma s8_doubledArmMarginalPlus_sub_traceNorm_le {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (Ψ₁ Ψ₂ : Matrix (Config Λ d) (Config Λ d) ℂ) :
    traceNorm (doubledArmMarginalPlus geom Ψ₁ - doubledArmMarginalPlus geom Ψ₂) ≤
      traceNorm (ketMatState Ψ₁ - ketMatState Ψ₂) := by
  have heq : doubledArmMarginalPlus geom Ψ₁ - doubledArmMarginalPlus geom Ψ₂ =
      Matrix.of fun x y =>
        ∑ e : Config geom.envSitesPlus d × Config geom.envSitesPlus d,
          (ketMatState Ψ₁ - ketMatState Ψ₂)
            (s8_doubledEquivPlus geom (x, e)) (s8_doubledEquivPlus geom (y, e)) := by
    ext x y
    simp [Matrix.sub_apply, s8_doubledArmMarginalPlus_apply, Finset.sum_sub_distrib]
  rw [heq]
  exact s8_traceNorm_mg_le (s8_doubledEquivPlus geom) (ketMatState Ψ₁ - ketMatState Ψ₂)

lemma s8_doubledArmMarginalPlus_posSemidef {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (Ψ : Matrix (Config Λ d) (Config Λ d) ℂ) :
    (doubledArmMarginalPlus geom Ψ).PosSemidef := by
  have heq : doubledArmMarginalPlus geom Ψ =
      ∑ e : Config geom.envSitesPlus d × Config geom.envSitesPlus d,
        (ketMatState Ψ).submatrix (fun x => s8_doubledEquivPlus geom (x, e))
          (fun x => s8_doubledEquivPlus geom (x, e)) := by
    ext x y; simp [s8_doubledArmMarginalPlus_apply, Matrix.sum_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun e _ =>
    (posSemidef_vecMulVec_self_star _).submatrix _

/-- Action of left and right enlarged-arm product operators on `doubledArmMarginalPlus`. -/
lemma s8_doubledArmMarginalPlus_mul {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (Ψ : Matrix (Config Λ d) (Config Λ d) ℂ)
    (L R : ∀ i : Fin p, Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) :
    doubledArmMarginalPlus geom (armEmbedPlus geom (kronPi L) * Ψ * armEmbedPlus geom (kronPi R)) =
      kronPi (fun i => L i ⊗ₖ (R i)ᵀ) * doubledArmMarginalPlus geom Ψ *
        (kronPi (fun i => L i ⊗ₖ (R i)ᵀ))ᴴ := by
  have hentry : ∀ (z : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
      (eP eR : Config geom.envSitesPlus d),
      (armEmbedPlus geom (kronPi L) * Ψ * armEmbedPlus geom (kronPi R))
        (s8_cfgEquivPlus geom (fun i => (z i).1, eP))
        (s8_cfgEquivPlus geom (fun i => (z i).2, eR)) =
      ∑ z' : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d,
        kronPi (fun i => L i ⊗ₖ (R i)ᵀ) z z' *
          Ψ (s8_cfgEquivPlus geom (fun i => (z' i).1, eP))
            (s8_cfgEquivPlus geom (fun i => (z' i).2, eR)) := by
    intro z eP eR
    rw [Matrix.mul_assoc, s8_armEmbedPlus_eq_submatrix, s8_armEmbedPlus_eq_submatrix,
      Matrix.mul_apply]
    have hR_step : ∀ u : Config Λ d,
        ∑ w : Config Λ d, Ψ u w *
          ((kronPi R ⊗ₖ (1 : Matrix (Config geom.envSitesPlus d)
            (Config geom.envSitesPlus d) ℂ)).submatrix
            (s8_cfgEquivPlus geom).symm (s8_cfgEquivPlus geom).symm)
            w (s8_cfgEquivPlus geom (fun i => (z i).2, eR)) =
        ∑ zR : ∀ i : Fin p, Config (geom.Uplus i) d,
          Ψ u (s8_cfgEquivPlus geom (zR, eR)) * kronPi R zR (fun i => (z i).2) := by
      intro u
      rw [← (s8_cfgEquivPlus geom).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun zR _ => ?_
      rw [Finset.sum_eq_single eR]
      · simp [submatrix_apply, kroneckerMap_apply]
      · intro eR' _ heR'
        simp [submatrix_apply, kroneckerMap_apply, one_apply, heR']
      · intro h; exact absurd (Finset.mem_univ eR) h
    rw [Finset.sum_congr rfl fun u _ => by rw [Matrix.mul_apply, hR_step u]]
    rw [← (s8_cfgEquivPlus geom).sum_comp, Fintype.sum_prod_type]
    have hL_step :
        ∑ zP : ∀ i : Fin p, Config (geom.Uplus i) d,
          ∑ eP' : Config geom.envSitesPlus d,
            ((kronPi L ⊗ₖ (1 : Matrix (Config geom.envSitesPlus d)
              (Config geom.envSitesPlus d) ℂ)).submatrix
              (s8_cfgEquivPlus geom).symm (s8_cfgEquivPlus geom).symm)
              (s8_cfgEquivPlus geom (fun i => (z i).1, eP)) (s8_cfgEquivPlus geom (zP, eP')) *
              ∑ zR : ∀ i : Fin p, Config (geom.Uplus i) d,
                Ψ (s8_cfgEquivPlus geom (zP, eP')) (s8_cfgEquivPlus geom (zR, eR)) *
                  kronPi R zR (fun i => (z i).2) =
        ∑ zP : ∀ i : Fin p, Config (geom.Uplus i) d,
          ∑ zR : ∀ i : Fin p, Config (geom.Uplus i) d,
            (kronPi L (fun i => (z i).1) zP * kronPi R zR (fun i => (z i).2)) *
              Ψ (s8_cfgEquivPlus geom (zP, eP)) (s8_cfgEquivPlus geom (zR, eR)) := by
      refine Finset.sum_congr rfl fun zP _ => ?_
      rw [Finset.sum_eq_single eP]
      · rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerMap_apply,
          one_apply_eq, mul_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun zR _ => by ring
      · intro eP' _ heP'
        rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerMap_apply,
          one_apply, if_neg (Ne.symm heP'), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ eP) h
    rw [hL_step]
    let ePair : (∀ i : Fin p, Config (geom.Uplus i) d) × (∀ i : Fin p, Config (geom.Uplus i) d) ≃
        (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) :=
      { toFun := fun pr i => (pr.1 i, pr.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => funext fun i => Prod.mk.eta }
    rw [← Fintype.sum_prod_type
      (fun pr : (∀ i : Fin p, Config (geom.Uplus i) d) × (∀ i : Fin p, Config (geom.Uplus i) d) =>
        (kronPi L (fun i => (z i).1) pr.1 * kronPi R pr.2 (fun i => (z i).2)) *
          Ψ (s8_cfgEquivPlus geom (pr.1, eP)) (s8_cfgEquivPlus geom (pr.2, eR))),
      ← ePair.symm.sum_comp]
    refine Finset.sum_congr rfl fun z' _ => ?_
    congr 1
    simp only [ePair, Equiv.coe_fn_symm_mk, kronPi, kroneckerMap_apply, transpose_apply,
      ← Finset.prod_mul_distrib]
  ext x y
  let W_mat := kronPi (fun i => L i ⊗ₖ (R i)ᵀ)
  change doubledArmMarginalPlus geom
      (armEmbedPlus geom (kronPi L) * Ψ * armEmbedPlus geom (kronPi R)) x y =
    (W_mat * doubledArmMarginalPlus geom Ψ * W_matᴴ) x y
  simp only [s8_doubledArmMarginalPlus_apply, Fintype.sum_prod_type, ketMatState,
    vecMulVec_apply, Pi.star_apply, ketMat, s8_doubledEquivPlus, Equiv.coe_fn_mk, hentry]
  have hrhs : (W_mat * doubledArmMarginalPlus geom Ψ * W_matᴴ) x y =
      ∑ z₂ : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d,
        ∑ z₁ : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d,
          ∑ eP : Config geom.envSitesPlus d,
            ∑ eR : Config geom.envSitesPlus d,
              W_mat x z₁ *
                Ψ (s8_cfgEquivPlus geom (fun i => (z₁ i).1, eP))
                  (s8_cfgEquivPlus geom (fun i => (z₁ i).2, eR)) *
                star (Ψ (s8_cfgEquivPlus geom (fun i => (z₂ i).1, eP))
                        (s8_cfgEquivPlus geom (fun i => (z₂ i).2, eR))) *
                star (W_mat y z₂) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, s8_doubledArmMarginalPlus_apply,
      Fintype.sum_prod_type, ketMatState, vecMulVec_apply, Pi.star_apply, ketMat,
      s8_doubledEquivPlus, Equiv.coe_fn_mk, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₁ _ =>
      Finset.sum_congr rfl fun eP _ => Finset.sum_congr rfl fun eR _ => by ring
  rw [hrhs]
  have hlhs :
      (∑ eP : Config geom.envSitesPlus d,
        ∑ eR : Config geom.envSitesPlus d,
          (∑ z₁, W_mat x z₁ *
              Ψ (s8_cfgEquivPlus geom (fun i => (z₁ i).1, eP))
                (s8_cfgEquivPlus geom (fun i => (z₁ i).2, eR))) *
            star (∑ z₂, W_mat y z₂ *
              Ψ (s8_cfgEquivPlus geom (fun i => (z₂ i).1, eP))
                (s8_cfgEquivPlus geom (fun i => (z₂ i).2, eR)))) =
      ∑ eP : Config geom.envSitesPlus d,
        ∑ eR : Config geom.envSitesPlus d,
          ∑ z₂ : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d,
            ∑ z₁ : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d,
              W_mat x z₁ *
                Ψ (s8_cfgEquivPlus geom (fun i => (z₁ i).1, eP))
                  (s8_cfgEquivPlus geom (fun i => (z₁ i).2, eR)) *
                star (Ψ (s8_cfgEquivPlus geom (fun i => (z₂ i).1, eP))
                        (s8_cfgEquivPlus geom (fun i => (z₂ i).2, eR))) *
                star (W_mat y z₂) := by
    refine Finset.sum_congr rfl fun eP _ => Finset.sum_congr rfl fun eR _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [star_mul]
    ring
  change (∑ eP : Config geom.envSitesPlus d,
        ∑ eR : Config geom.envSitesPlus d,
          (∑ z₁, W_mat x z₁ *
              Ψ (s8_cfgEquivPlus geom (fun i => (z₁ i).1, eP))
                (s8_cfgEquivPlus geom (fun i => (z₁ i).2, eR))) *
            star (∑ z₂, W_mat y z₂ *
              Ψ (s8_cfgEquivPlus geom (fun i => (z₂ i).1, eP))
                (s8_cfgEquivPlus geom (fun i => (z₂ i).2, eR)))) = _
  rw [hlhs]
  trans (∑ eP : Config geom.envSitesPlus d,
    ∑ z₂ : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d,
      ∑ eR : Config geom.envSitesPlus d,
        ∑ z₁ : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d,
          W_mat x z₁ *
            Ψ (s8_cfgEquivPlus geom (fun i => (z₁ i).1, eP))
              (s8_cfgEquivPlus geom (fun i => (z₁ i).2, eR)) *
            star (Ψ (s8_cfgEquivPlus geom (fun i => (z₂ i).1, eP))
                    (s8_cfgEquivPlus geom (fun i => (z₂ i).2, eR))) *
            star (W_mat y z₂))
  · exact Finset.sum_congr rfl fun eP _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  trans (∑ eP : Config geom.envSitesPlus d,
    ∑ z₁ : ∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d,
      ∑ eR : Config geom.envSitesPlus d,
        W_mat x z₁ *
          Ψ (s8_cfgEquivPlus geom (fun i => (z₁ i).1, eP))
            (s8_cfgEquivPlus geom (fun i => (z₁ i).2, eR)) *
          star (Ψ (s8_cfgEquivPlus geom (fun i => (z₂ i).1, eP))
                  (s8_cfgEquivPlus geom (fun i => (z₂ i).2, eR))) *
          star (W_mat y z₂))
  · exact Finset.sum_congr rfl fun eP _ => Finset.sum_comm
  exact Finset.sum_comm

/-- Tracing out reference arms `Uplus_i` and physical buffers `Uplus_i \ U_i` from doubled `Uplus`
marginals down to physical `U`. -/
noncomputable def s8_doubledPlusToUEquiv {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) :
    (∀ i : Fin p, Config (geom.U i) d) ×
      (∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d) ≃
      (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) where
  toFun ur i := (s8_armSplitUplus geom i (ur.1 i, (ur.2 i).1), (ur.2 i).2)
  invFun z :=
    (fun i => ((s8_armSplitUplus geom i).symm (z i).1).1,
     fun i => (((s8_armSplitUplus geom i).symm (z i).1).2, (z i).2))
  left_inv := by
    rintro ⟨u, r⟩
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    intro z
    funext i
    dsimp only
    have h1 : (((s8_armSplitUplus geom i).symm (z i).1).1,
        ((s8_armSplitUplus geom i).symm (z i).1).2) =
        (s8_armSplitUplus geom i).symm (z i).1 := Prod.mk.eta
    rw [h1, Equiv.apply_symm_apply]

noncomputable def s8_traceDoubledPlusToU {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (X : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ) :
    Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ :=
  fun u₁ u₂ =>
    ∑ rest : ∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d,
      X (s8_doubledPlusToUEquiv geom (u₁, rest)) (s8_doubledPlusToUEquiv geom (u₂, rest))

lemma s8_traceDoubledPlusToU_sub {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (X Y : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                  (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ) :
    s8_traceDoubledPlusToU geom (X - Y) =
      s8_traceDoubledPlusToU geom X - s8_traceDoubledPlusToU geom Y := by
  ext u₁ u₂; simp [s8_traceDoubledPlusToU, Finset.sum_sub_distrib]

lemma s8_traceDoubledPlusToU_add {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (X Y : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                  (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ) :
    s8_traceDoubledPlusToU geom (X + Y) =
      s8_traceDoubledPlusToU geom X + s8_traceDoubledPlusToU geom Y := by
  ext u₁ u₂; simp [s8_traceDoubledPlusToU, Finset.sum_add_distrib]

lemma s8_traceDoubledPlusToU_trace {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (X : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ) :
    (s8_traceDoubledPlusToU geom X).trace = X.trace := by
  unfold trace
  simp only [diag_apply, s8_traceDoubledPlusToU]
  rw [← (s8_doubledPlusToUEquiv geom).sum_comp, Fintype.sum_prod_type]

lemma s8_traceDoubledPlusToU_posSemidef {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    {X : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ}
    (hX : X.PosSemidef) :
    (s8_traceDoubledPlusToU geom X).PosSemidef := by
  have heq : s8_traceDoubledPlusToU geom X =
      ∑ rest : ∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d,
        X.submatrix (fun u => s8_doubledPlusToUEquiv geom (u, rest))
          (fun u => s8_doubledPlusToUEquiv geom (u, rest)) := by
    ext u₁ u₂; simp [s8_traceDoubledPlusToU, Matrix.sum_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun _ _ => hX.submatrix _

lemma s8_traceDoubledPlusToU_traceNorm_le {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (X : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ) :
    traceNorm (s8_traceDoubledPlusToU geom X) ≤ traceNorm X := by
  have hM : (Matrix.of fun u₁ u₂ =>
      ∑ rest : ∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d,
        X (s8_doubledPlusToUEquiv geom (u₁, rest)) (s8_doubledPlusToUEquiv geom (u₂, rest))) =
      s8_traceDoubledPlusToU geom X := by
    ext u₁ u₂; rfl
  rw [← hM]
  exact s8_traceNorm_mg_le (s8_doubledPlusToUEquiv geom) X

lemma s8_traceDoubledPlusToU_kronPi {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (A : ∀ i : Fin p, Matrix (Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                             (Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ) :
    s8_traceDoubledPlusToU geom (kronPi A) =
      kronPi (fun i => fun u₁ u₂ : Config (geom.U i) d =>
        ∑ br : Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d,
          A i (s8_armSplitUplus geom i (u₁, br.1), br.2)
              (s8_armSplitUplus geom i (u₂, br.1), br.2)) := by
  ext u₁ u₂
  simp only [s8_traceDoubledPlusToU, kronPi, s8_doubledPlusToUEquiv, Equiv.coe_fn_mk]
  exact (Fintype.prod_sum fun i (br : Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d) =>
    A i (s8_armSplitUplus geom i (u₁ i, br.1), br.2)
        (s8_armSplitUplus geom i (u₂ i, br.1), br.2)).symm

lemma s8_traceDoubledPlusToU_sepConeP {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    {σ : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ}
    (hσ : σ ∈ SepConeP (fun i => Config (geom.Uplus i) d × Config (geom.Uplus i) d)) :
    s8_traceDoubledPlusToU geom σ ∈ SepConeP (fun i => Config (geom.U i) d) := by
  unfold SepConeP at hσ ⊢
  induction hσ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    apply AddSubmonoid.subset_closure
    refine ⟨fun i => fun u₁ u₂ : Config (geom.U i) d =>
      ∑ br : Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d,
        A i (s8_armSplitUplus geom i (u₁, br.1), br.2)
            (s8_armSplitUplus geom i (u₂, br.1), br.2), ?_,
      s8_traceDoubledPlusToU_kronPi geom A⟩
    intro i
    have heq : (fun u₁ u₂ : Config (geom.U i) d =>
        ∑ br : Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d,
          A i (s8_armSplitUplus geom i (u₁, br.1), br.2)
              (s8_armSplitUplus geom i (u₂, br.1), br.2)) =
        ∑ br : Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d,
          (A i).submatrix (fun u => (s8_armSplitUplus geom i (u, br.1), br.2))
            (fun u => (s8_armSplitUplus geom i (u, br.1), br.2)) := by
      ext u₁ u₂; simp [Matrix.sum_apply]
    dsimp only
    rw [heq]
    exact Matrix.posSemidef_sum _ fun _ _ => (hA i).submatrix _
  | zero =>
    have h0 : s8_traceDoubledPlusToU (d := d) geom 0 = 0 := by
      ext u₁ u₂; simp [s8_traceDoubledPlusToU]
    rw [h0]; exact AddSubmonoid.zero_mem _
  | add x y _ _ hx hy =>
    rw [s8_traceDoubledPlusToU_add]; exact AddSubmonoid.add_mem _ hx hy

lemma s8_traceDoubledPlusToU_sepStateP {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    {σ : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ}
    (hσ : σ ∈ SepStateP (fun i => Config (geom.Uplus i) d × Config (geom.Uplus i) d)) :
    s8_traceDoubledPlusToU geom σ ∈ SepStateP (fun i => Config (geom.U i) d) :=
  ⟨s8_traceDoubledPlusToU_sepConeP geom hσ.1, by rw [s8_traceDoubledPlusToU_trace, hσ.2]⟩

lemma s8_traceDoubledPlusToU_doubledArmMarginalPlus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (Ψ : Matrix (Config Λ d) (Config Λ d) ℂ) :
    s8_traceDoubledPlusToU geom (doubledArmMarginalPlus geom Ψ) =
      armMarginal geom (Ψ * Ψᴴ) := by
  let eBufEnv : (∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d) × Config geom.envSitesPlus d ≃
      Config geom.envSites d :=
    { toFun := fun be w =>
        if h : ∃ i : Fin p, w.1 ∈ geom.Uplus i then
          be.1 (Classical.choose h)
            ⟨w.1, Finset.mem_sdiff.mpr ⟨Classical.choose_spec h, (Finset.mem_filter.mp w.2).2 _⟩⟩
        else
          be.2 ⟨w.1, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp w.2).1, fun i hi => h ⟨i, hi⟩⟩⟩
      invFun := fun env =>
        (fun i x => env ⟨x.1, Finset.mem_filter.mpr
          ⟨geom.Uplus_sub i (Finset.mem_sdiff.mp x.2).1, fun j hj => by
            by_cases hij : j = i
            · subst hij; exact (Finset.mem_sdiff.mp x.2).2 hj
            · exact Finset.disjoint_left.mp (geom.Uplus_disj hij) (geom.U_sub_plus j hj)
                (Finset.mem_sdiff.mp x.2).1⟩⟩,
         fun y => env ⟨y.1, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp y.2).1, fun j hj =>
            (Finset.mem_filter.mp y.2).2 j (geom.U_sub_plus j hj)⟩⟩)
      left_inv := by
        rintro ⟨b, e⟩
        apply Prod.ext
        · funext i x
          have hex : ∃ k : Fin p, x.1 ∈ geom.Uplus k := ⟨i, (Finset.mem_sdiff.mp x.2).1⟩
          simp only [dif_pos hex]
          have hki : Classical.choose hex = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (geom.Uplus_disj hne)
              (Classical.choose_spec hex) (Finset.mem_sdiff.mp x.2).1
          exact s8_dep_cfg_eq (S := fun k => geom.Uplus k \ geom.U k) b hki x.1 _ x.2
        · funext y
          have hnot : ¬ ∃ i : Fin p, y.1 ∈ geom.Uplus i := by
            rintro ⟨i, hi⟩; exact (Finset.mem_filter.mp y.2).2 i hi
          simp only [dif_neg hnot]
      right_inv := by
        intro env; funext w
        by_cases h : ∃ i : Fin p, w.1 ∈ geom.Uplus i <;> simp [h] }
  have hcompat : ∀ (u : ∀ i : Fin p, Config (geom.U i) d)
      (buf : ∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d)
      (eP : Config geom.envSitesPlus d),
      s8_cfgEquivPlus geom (fun i => s8_armSplitUplus geom i (u i, buf i), eP) =
        s8_cfgEquivU geom (u, eBufEnv (buf, eP)) := by
    intro u buf eP
    funext v
    change (if h : ∃ i : Fin p, v.1 ∈ geom.Uplus i then
        s8_armSplitUplus geom (Classical.choose h)
          (u (Classical.choose h), buf (Classical.choose h)) ⟨v.1, Classical.choose_spec h⟩
      else eP ⟨v.1, show v.1 ∈ geom.envSitesPlus from
        Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩) =
      (if h : ∃ i : Fin p, v.1 ∈ geom.U i then
        u (Classical.choose h) ⟨v.1, Classical.choose_spec h⟩
      else eBufEnv (buf, eP) ⟨v.1, show v.1 ∈ geom.envSites from
        Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩)
    by_cases hU : ∃ i : Fin p, v.1 ∈ geom.U i
    · have hUp : ∃ i : Fin p, v.1 ∈ geom.Uplus i :=
        let ⟨i, hi⟩ := hU; ⟨i, geom.U_sub_plus i hi⟩
      rw [dif_pos hUp, dif_pos hU]
      have heq_i : Classical.choose hUp = Classical.choose hU := by
        by_contra hne
        exact Finset.disjoint_left.mp (geom.Uplus_disj hne)
          (Classical.choose_spec hUp) (geom.U_sub_plus _ (Classical.choose_spec hU))
      let g : ∀ i : Fin p, Config (geom.Uplus i) d :=
        fun i => s8_armSplitUplus geom i (u i, buf i)
      change g (Classical.choose hUp) ⟨v.1, Classical.choose_spec hUp⟩ = _
      rw [s8_dep_cfg_eq g heq_i v.1 (Classical.choose_spec hUp)
        (geom.U_sub_plus _ (Classical.choose_spec hU))]
      dsimp only [g, s8_armSplitUplus]
      simp [Classical.choose_spec hU]
    · rw [dif_neg hU]
      by_cases hUp : ∃ i : Fin p, v.1 ∈ geom.Uplus i
      · rw [dif_pos hUp]
        have hnotUi₁ : v.1 ∉ geom.U (Classical.choose hUp) := fun h => hU ⟨_, h⟩
        dsimp only [s8_armSplitUplus, eBufEnv, Equiv.coe_fn_mk]
        rw [dif_neg hnotUi₁, dif_pos hUp]
      · rw [dif_neg hUp]
        dsimp only [eBufEnv, Equiv.coe_fn_mk]
        rw [dif_neg hUp]
  let eRest : (∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d) ×
      (∀ i : Fin p, Config (geom.Uplus i) d) ≃
      (∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d × Config (geom.Uplus i) d) :=
    { toFun := fun br i => (br.1 i, br.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun i => Prod.mk.eta }
  ext u₁ u₂
  simp only [s8_traceDoubledPlusToU, s8_armMarginal_apply, Matrix.mul_apply,
    conjTranspose_apply]
  rw [← eRest.sum_comp, Fintype.sum_prod_type]
  simp only [s8_doubledArmMarginalPlus_apply, Fintype.sum_prod_type, ketMatState,
    vecMulVec_apply, Pi.star_apply, ketMat, s8_doubledEquivPlus, Equiv.coe_fn_mk,
    s8_doubledPlusToUEquiv, eRest, hcompat]
  have hswap :
      ∑ buf : ∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d,
        ∑ ref : ∀ i : Fin p, Config (geom.Uplus i) d,
          ∑ eP : Config geom.envSitesPlus d,
            ∑ eR : Config geom.envSitesPlus d,
              Ψ (s8_cfgEquivU geom (u₁, eBufEnv (buf, eP))) (s8_cfgEquivPlus geom (ref, eR)) *
                star (Ψ (s8_cfgEquivU geom (u₂, eBufEnv (buf, eP)))
                  (s8_cfgEquivPlus geom (ref, eR))) =
      ∑ buf : ∀ i : Fin p, Config (geom.Uplus i \ geom.U i) d,
        ∑ eP : Config geom.envSitesPlus d,
          ∑ ref : ∀ i : Fin p, Config (geom.Uplus i) d,
            ∑ eR : Config geom.envSitesPlus d,
              Ψ (s8_cfgEquivU geom (u₁, eBufEnv (buf, eP))) (s8_cfgEquivPlus geom (ref, eR)) *
                star (Ψ (s8_cfgEquivU geom (u₂, eBufEnv (buf, eP)))
                  (s8_cfgEquivPlus geom (ref, eR))) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  conv_rhs =>
    rw [← eBufEnv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun buf _ => Finset.sum_congr rfl fun eP _ => ?_
  conv_rhs =>
    rw [← (s8_cfgEquivPlus geom).sum_comp, Fintype.sum_prod_type]

/-- Single-arm Kronecker embedding `O_i` on arm `i` and `1` on arms `k ≠ i`. -/
def s8_singleArmKron {p : ℕ} (α : Fin p → Type*)
    [∀ k, DecidableEq (α k)] (i : Fin p) (O : Matrix (α i) (α i) ℂ) :
    Matrix (∀ k, α k) (∀ k, α k) ℂ :=
  kronPi fun k => if h : k = i then h ▸ O else 1

lemma s8_singleArmKron_conjTranspose {p : ℕ} (α : Fin p → Type*)
    [∀ k, DecidableEq (α k)] (i : Fin p) (O : Matrix (α i) (α i) ℂ) :
    (s8_singleArmKron α i O)ᴴ = s8_singleArmKron α i Oᴴ := by
  rw [s8_singleArmKron, kronPi_conjTranspose, s8_singleArmKron]
  congr 1; funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma s8_singleArmKron_mul_same {p : ℕ} (α : Fin p → Type*)
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin p) (O₁ O₂ : Matrix (α i) (α i) ℂ) :
    s8_singleArmKron α i O₁ * s8_singleArmKron α i O₂ = s8_singleArmKron α i (O₁ * O₂) := by
  rw [s8_singleArmKron, s8_singleArmKron, kronPi_mul, s8_singleArmKron]
  congr 1; funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma s8_singleArmKron_commute_of_ne {p : ℕ} (α : Fin p → Type*)
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {i j : Fin p} (hij : i ≠ j) (O₁ : Matrix (α i) (α i) ℂ) (O₂ : Matrix (α j) (α j) ℂ) :
    Commute (s8_singleArmKron α i O₁) (s8_singleArmKron α j O₂) := by
  change s8_singleArmKron α i O₁ * s8_singleArmKron α j O₂ =
    s8_singleArmKron α j O₂ * s8_singleArmKron α i O₁
  rw [s8_singleArmKron, s8_singleArmKron, kronPi_mul, kronPi_mul]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

lemma s8_singleArmKron_smul {p : ℕ} (α : Fin p → Type*)
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin p) (c : ℂ) (O : Matrix (α i) (α i) ℂ) :
    c • s8_singleArmKron α i O = s8_singleArmKron α i (c • O) := by
  ext x y
  simp only [s8_singleArmKron, kronPi, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∀ M : Matrix (α i) (α i) ℂ,
      ∏ k ∈ Finset.univ.erase i,
        (if h : k = i then h ▸ M else (1 : Matrix (α k) (α k) ℂ)) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase i,
        (1 : Matrix (α k) (α k) ℂ) (x k) (y k) :=
    fun M => Finset.prod_congr rfl fun k hk => by rw [dif_neg (Finset.ne_of_mem_erase hk)]
  rw [hrest, hrest]
  simp [mul_assoc]

lemma s8_singleArmKron_exp {p : ℕ} (α : Fin p → Type*)
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin p)
    {O : Matrix (α i) (α i) ℂ} (hO : O.IsHermitian) (c : ℂ) :
    NormedSpace.exp (s8_singleArmKron α i (c • O)) =
      s8_singleArmKron α i (NormedSpace.exp (c • O)) := by
  obtain ⟨U, lam, hU1, hU2, hspec, -, -⟩ := s8_spec O hO
  have hinvU : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU1
  have huU : IsUnit U := ⟨⟨U, Uᴴ, hU1, hU2⟩, rfl⟩
  have hcO : c • O = U * diagonal (fun z => c * ((lam z : ℝ) : ℂ)) * U⁻¹ := by
    rw [hinvU, hspec, s8_smul_ud_complex]
  let Uk := s8_singleArmKron α i U
  have h1_kron : s8_singleArmKron α i (1 : Matrix (α i) (α i) ℂ) = 1 := by
    unfold s8_singleArmKron
    have : (fun k : Fin p => if h : k = i then h ▸ (1 : Matrix (α i) (α i) ℂ) else 1) =
        fun _ => 1 := by
      funext k
      by_cases h : k = i
      · subst h; simp
      · simp [h]
    rw [this, kronPi_one]
  have hUk1 : Uk * Ukᴴ = 1 := by
    dsimp only [Uk]
    rw [s8_singleArmKron_conjTranspose, s8_singleArmKron_mul_same, hU1, h1_kron]
  have hUk2 : Ukᴴ * Uk = 1 := by
    dsimp only [Uk]
    rw [s8_singleArmKron_conjTranspose, s8_singleArmKron_mul_same, hU2, h1_kron]
  have hinvUk : Uk⁻¹ = Ukᴴ := Matrix.inv_eq_right_inv hUk1
  have huUk : IsUnit Uk := ⟨⟨Uk, Ukᴴ, hUk1, hUk2⟩, rfl⟩
  have hdiag_eq : ∀ d_i : α i → ℂ,
      s8_singleArmKron α i (diagonal d_i) = diagonal (fun x => d_i (x i)) := by
    intro d_i
    ext x y
    simp only [s8_singleArmKron, kronPi, diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte, diagonal_apply_eq]
      have hrest : ∏ k ∈ Finset.univ.erase i,
          (if h : k = i then h ▸ diagonal d_i else (1 : Matrix (α k) (α k) ℂ)) (x k) (x k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hne : k ≠ i := Finset.ne_of_mem_erase hk
        simp [hne]
      rw [hrest, mul_one]
    · rw [if_neg hxy]
      obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      by_cases hki : k = i
      · subst hki; simp [hk]
      · simp [hki, one_apply, hk]
  have harg : s8_singleArmKron α i (c • O) =
      Uk * s8_singleArmKron α i (diagonal (fun z => c * ((lam z : ℝ) : ℂ))) * Uk⁻¹ := by
    rw [hcO, hinvU, hinvUk]
    dsimp only [Uk]
    rw [s8_singleArmKron_conjTranspose, s8_singleArmKron_mul_same, s8_singleArmKron_mul_same]
  rw [harg, Matrix.exp_conj _ _ huUk, hcO, Matrix.exp_conj _ _ huU, hinvU, hinvUk]
  dsimp only [Uk]
  rw [← s8_singleArmKron_mul_same, ← s8_singleArmKron_mul_same, ← s8_singleArmKron_conjTranspose]
  congr 2
  rw [hdiag_eq, Matrix.exp_diagonal, Matrix.exp_diagonal, hdiag_eq]
  congr 1; funext x; simp [Pi.coe_exp]

lemma s8_singleArmKron_one {p : ℕ} (α : Fin p → Type*)
    [∀ k, DecidableEq (α k)] (i : Fin p) :
    s8_singleArmKron α i (1 : Matrix (α i) (α i) ℂ) = 1 := by
  unfold s8_singleArmKron
  have : (fun k : Fin p => if h : k = i then h ▸ (1 : Matrix (α i) (α i) ℂ) else 1) =
      fun _ => 1 := by
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  rw [this, kronPi_one]

lemma s8_singleArmKron_zero {p : ℕ} (α : Fin p → Type*)
    [∀ k, DecidableEq (α k)] (i : Fin p) :
    s8_singleArmKron α i (0 : Matrix (α i) (α i) ℂ) = 0 := by
  ext x y
  simp only [s8_singleArmKron, kronPi, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma s8_singleArmKron_add {p : ℕ} (α : Fin p → Type*)
    [∀ k, DecidableEq (α k)] (i : Fin p) (X Y : Matrix (α i) (α i) ℂ) :
    s8_singleArmKron α i (X + Y) = s8_singleArmKron α i X + s8_singleArmKron α i Y := by
  ext z₁ z₂
  simp only [s8_singleArmKron, kronPi, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∀ M : Matrix (α i) (α i) ℂ,
      ∏ k ∈ Finset.univ.erase i,
        (if h : k = i then h ▸ M else (1 : Matrix (α k) (α k) ℂ)) (z₁ k) (z₂ k) =
      ∏ k ∈ Finset.univ.erase i, (1 : Matrix (α k) (α k) ℂ) (z₁ k) (z₂ k) :=
    fun M => Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [hrest, hrest, hrest]
  simp [add_mul]

noncomputable def s8_singleArmKronAlgHom {p : ℕ} (α : Fin p → Type*)
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin p) :
    Matrix (α i) (α i) ℂ →ₐ[ℂ] Matrix (∀ k, α k) (∀ k, α k) ℂ where
  toFun := s8_singleArmKron α i
  map_one' := s8_singleArmKron_one α i
  map_mul' x y := (s8_singleArmKron_mul_same α i x y).symm
  map_zero' := s8_singleArmKron_zero α i
  map_add' := s8_singleArmKron_add α i
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← s8_singleArmKron_smul, s8_singleArmKron_one]

lemma s8_singleArmKron_exp_any {p : ℕ} (α : Fin p → Type*)
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] (i : Fin p) (O : Matrix (α i) (α i) ℂ) :
    NormedSpace.exp (s8_singleArmKron α i O) = s8_singleArmKron α i (NormedSpace.exp O) :=
  (s8_algHom_map_exp (s8_singleArmKronAlgHom α i) O).symm

lemma s8_exp_sum_singleArmKron_any {p : ℕ} (α : Fin p → Type*)
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (Mi : ∀ i : Fin p, Matrix (α i) (α i) ℂ) :
    NormedSpace.exp (∑ i : Fin p, s8_singleArmKron α i (Mi i)) =
      kronPi (fun i => NormedSpace.exp (Mi i)) := by
  have hcomm : ∀ s : Finset (Fin p),
      NormedSpace.exp (∑ i ∈ s, s8_singleArmKron α i (Mi i)) =
        kronPi (fun k => if k ∈ s then NormedSpace.exp (Mi k) else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ↓reduceIte]
      exact kronPi_one.symm
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hcomm_is : Commute (s8_singleArmKron α i (Mi i))
          (∑ j ∈ s, s8_singleArmKron α j (Mi j)) := by
        apply Commute.sum_right
        intro j hj
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        exact s8_singleArmKron_commute_of_ne α hij (Mi i) (Mi j)
      rw [Matrix.exp_add_of_commute _ _ hcomm_is, ih,
        s8_singleArmKron_exp_any α i (Mi i), s8_singleArmKron, kronPi_mul]
      congr 1; funext k
      by_cases hki : k = i
      · subst hki; simp [hi]
      · simp [hki]
  simpa using hcomm Finset.univ

lemma s8_exp_sum_singleArmKron {p : ℕ} (α : Fin p → Type*)
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (Ai : ∀ i : Fin p, Matrix (α i) (α i) ℂ) (hAi : ∀ i, (Ai i).IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • ∑ i : Fin p, s8_singleArmKron α i (Ai i)) =
      kronPi (fun i => NormedSpace.exp (c • Ai i)) := by
  rw [Finset.smul_sum]
  have hcomm : ∀ s : Finset (Fin p),
      NormedSpace.exp (∑ i ∈ s, c • s8_singleArmKron α i (Ai i)) =
        kronPi (fun k => if k ∈ s then NormedSpace.exp (c • Ai k) else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ↓reduceIte]
      exact kronPi_one.symm
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hcomm_is : Commute (c • s8_singleArmKron α i (Ai i))
          (∑ j ∈ s, c • s8_singleArmKron α j (Ai j)) := by
        apply Commute.sum_right
        intro j hj
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        exact ((s8_singleArmKron_commute_of_ne α hij (Ai i) (Ai j)).smul_left c).smul_right c
      rw [Matrix.exp_add_of_commute _ _ hcomm_is, ih, s8_singleArmKron_smul,
        s8_singleArmKron_exp α i (hAi i) c, s8_singleArmKron, kronPi_mul]
      congr 1; funext k
      by_cases hki : k = i
      · subst hki; simp [hi]
      · simp [hki]
  simpa using hcomm Finset.univ

/-- Extract an operator on `Config (geom.Uplus i) d` from `SupportedOn (geom.Uplus i) O`. -/
lemma s8_extract_uplus {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (i : Fin p)
    {O : Matrix (Config Λ d) (Config Λ d) ℂ} (hsupp : SupportedOn (geom.Uplus i) O) :
    ∃ O_plus : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ,
      O = armEmbedPlus geom (s8_singleArmKron (fun k => Config (geom.Uplus k) d) i O_plus) ∧
      (2 ≤ d → O.IsHermitian → O_plus.IsHermitian) := by
  obtain ⟨O_loc, hO_loc⟩ := hsupp
  let O_plus : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ :=
    fun x y =>
      O_loc (fun u => x ⟨u.1, (Finset.mem_inter.mp u.2).1⟩)
            (fun u => y ⟨u.1, (Finset.mem_inter.mp u.2).1⟩)
  have heq : O = armEmbedPlus geom
      (s8_singleArmKron (fun k => Config (geom.Uplus k) d) i O_plus) := by
    ext p_cfg q_cfg
    rw [hO_loc]
    simp only [armEmbedPlus, s8_singleArmKron, kronPi]
    by_cases hcond : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ geom.Uplus i → p_cfg x = q_cfg x
    · rw [if_pos hcond]
      have hcond_all : ∀ v : {v : Site D // v ∈ Λ},
          (∀ k : Fin p, v.1 ∉ geom.Uplus k) → p_cfg v = q_cfg v :=
        fun v hv => hcond v (hv i)
      rw [if_pos hcond_all, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte]
      have hrest : ∏ k ∈ Finset.univ.erase i,
          (if h : k = i then h ▸ O_plus
           else (1 : Matrix (Config (geom.Uplus k) d) (Config (geom.Uplus k) d) ℂ))
            (fun u => p_cfg ⟨u.1, geom.Uplus_sub k u.2⟩)
            (fun u => q_cfg ⟨u.1, geom.Uplus_sub k u.2⟩) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        rw [dif_neg hki, one_apply]
        have heq_k : (fun u : {u // u ∈ geom.Uplus k} => p_cfg ⟨u.1, geom.Uplus_sub k u.2⟩) =
            (fun u : {u // u ∈ geom.Uplus k} => q_cfg ⟨u.1, geom.Uplus_sub k u.2⟩) := by
          funext u
          refine hcond ⟨u.1, geom.Uplus_sub k u.2⟩ ?_
          exact Finset.disjoint_left.mp (geom.Uplus_disj hki) u.2
        rw [if_pos heq_k]
      rw [hrest, mul_one]
    · rw [if_neg hcond]
      by_cases hcond_all : ∀ v : {v : Site D // v ∈ Λ},
          (∀ k : Fin p, v.1 ∉ geom.Uplus k) → p_cfg v = q_cfg v
      · rw [if_pos hcond_all]
        push Not at hcond
        obtain ⟨x, hx_not, hpxq⟩ := hcond
        obtain ⟨k, hk⟩ : ∃ k : Fin p, x.1 ∈ geom.Uplus k := by
          by_contra hall; push Not at hall; exact hpxq (hcond_all x hall)
        have hki : k ≠ i := fun h => hx_not (h ▸ hk)
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [dif_neg hki, one_apply]
        have hneq_k : (fun u : {u // u ∈ geom.Uplus k} => p_cfg ⟨u.1, geom.Uplus_sub k u.2⟩) ≠
            (fun u : {u // u ∈ geom.Uplus k} => q_cfg ⟨u.1, geom.Uplus_sub k u.2⟩) := by
          intro heq_k
          exact hpxq (congrFun heq_k ⟨x.1, hk⟩)
        rw [if_neg hneq_k]
      · rw [if_neg hcond_all]
  refine ⟨O_plus, heq, fun hd hHerm => ?_⟩
  let α_plus : Fin p → Type := fun k => Config (geom.Uplus k) d
  have h1 : armEmbedPlus geom (s8_singleArmKron α_plus i O_plusᴴ) =
      armEmbedPlus geom (s8_singleArmKron α_plus i O_plus) := by
    rw [← s8_singleArmKron_conjTranspose α_plus, ← s8_armEmbedPlus_conjTranspose,
      ← heq, hHerm.eq]
  have h2 := s8_armEmbedPlus_inj hd geom h1
  have ⟨z₀⟩ := s8_pi_config_nonempty hd geom.Uplus
  ext x y
  let zx : ∀ k, Config (geom.Uplus k) d := fun k => if h : k = i then h ▸ x else z₀ k
  let zy : ∀ k, Config (geom.Uplus k) d := fun k => if h : k = i then h ▸ y else z₀ k
  have h3 := congrFun (congrFun h2 zx) zy
  simp only [s8_singleArmKron, kronPi, α_plus] at h3
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at h3
  have hrest : ∀ M : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ,
      ∏ k ∈ Finset.univ.erase i,
        (if h : k = i then h ▸ M
         else (1 : Matrix (Config (geom.Uplus k) d) (Config (geom.Uplus k) d) ℂ))
          (zx k) (zy k) = 1 := by
    intro M
    refine Finset.prod_eq_one fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [dif_neg hki, one_apply, if_pos]
    simp [zx, zy, hki]
  rw [hrest, hrest, mul_one, mul_one] at h3
  simpa [zx, zy] using h3

lemma s8_supportedOn_conjTranspose {D d : ℕ} {Λ S : Finset (Site D)}
    {O : Matrix (Config Λ d) (Config Λ d) ℂ} (hO : SupportedOn S O) :
    SupportedOn S Oᴴ := by
  obtain ⟨O_loc, hO_loc⟩ := hO
  refine ⟨O_locᴴ, fun p q => ?_⟩
  simp only [conjTranspose_apply, hO_loc]
  have hiff : (∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → q x = p x) ↔
      (∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x) :=
    ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩
  by_cases hc : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (mt hiff.mp hc), if_neg hc, star_zero]

/-- Single-arm localized representation of `(A.arm i)` on `Config (geom.U i) d`. -/
def s8_armFieldLoc {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (i : Fin p) :
    Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ :=
  (((A.arm i).scalar : ℝ) : ℂ) • (1 : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ) +
    ∑ j : Fin (A.arm i).numStrings,
      (((A.arm i).coeff j : ℝ) : ℂ) •
        Matrix.of fun p_i q_i : Config (geom.U i) d =>
          ∏ u : {u : Site D // u ∈ geom.U i},
            B.elem ((A.arm i).idx j ⟨u.1, geom.U_sub i u.2⟩) (p_i u) (q_i u)

lemma s8_armFieldLoc_isHermitian {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (i : Fin p) :
    (s8_armFieldLoc A i).IsHermitian := by
  unfold s8_armFieldLoc Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  ext p_i q_i
  simp only [conjTranspose_apply, of_apply, star_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  exact congrFun (congrFun (B.elem_herm _) (p_i u)) (q_i u)

lemma s8_armField_arm_eq_armEmbed {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (i : Fin p) :
    (A.arm i).toMatrix =
      armEmbed geom (s8_singleArmKron (fun k => Config (geom.U k) d) i (s8_armFieldLoc A i)) := by
  let α_U : Fin p → Type := fun k => Config (geom.U k) d
  have h1_single : s8_singleArmKron α_U i 1 = 1 := s8_singleArmKron_one α_U i
  have hlin : ∀ (X Y : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ),
      s8_singleArmKron α_U i (X + Y) = s8_singleArmKron α_U i X + s8_singleArmKron α_U i Y :=
    s8_singleArmKron_add α_U i
  have hsum_single : ∀ (s : Finset (Fin (A.arm i).numStrings))
      (f : Fin (A.arm i).numStrings → Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ),
      s8_singleArmKron α_U i (∑ j ∈ s, f j) = ∑ j ∈ s, s8_singleArmKron α_U i (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact s8_singleArmKron_zero α_U i
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
  change (A.arm i).toMatrix = armEmbed geom (s8_singleArmKron α_U i (s8_armFieldLoc A i))
  unfold CanonicalField.toMatrix s8_armFieldLoc
  rw [hlin, ← s8_singleArmKron_smul α_U, h1_single, s8_armEmbed_add, s8_armEmbed_smul,
    s8_armEmbed_one, hsum_single, s8_armEmbed_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← s8_singleArmKron_smul α_U, s8_armEmbed_smul]
  congr 1
  ext p_cfg q_cfg
  simp only [tensorString, armEmbed, s8_singleArmKron, kronPi, α_U]
  have hzero_outside : ∀ v : {v : Site D // v ∈ Λ}, v.1 ∉ geom.U i →
      ((A.arm i).idx j v).val = 0 := by
    intro v hv
    by_contra hne
    have hmem : v.1 ∈ stringSupp ((A.arm i).idx j) :=
      Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩, rfl⟩
    exact hv (geom.K_sub i (A.arm_supp i j hmem))
  have hB0 : ∀ v : {v : Site D // v ∈ Λ}, v.1 ∉ geom.U i →
      B.elem ((A.arm i).idx j v) (p_cfg v) (q_cfg v) = if p_cfg v = q_cfg v then 1 else 0 := by
    intro v hv
    have hidx : (A.arm i).idx j v = ⟨0, by have := B.hd; nlinarith⟩ :=
      Fin.ext (hzero_outside v hv)
    rw [hidx, B.elem_zero, one_apply]
  by_cases hall : ∀ v : {v : Site D // v ∈ Λ}, v.1 ∉ geom.U i → p_cfg v = q_cfg v
  · have hcond : ∀ v : {v : Site D // v ∈ Λ}, (∀ k : Fin p, v.1 ∉ geom.U k) → p_cfg v = q_cfg v :=
      fun v hv => hall v (hv i)
    let M_str : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ :=
      Matrix.of fun p_i q_i : Config (geom.U i) d =>
        ∏ u : {u : Site D // u ∈ geom.U i},
          B.elem ((A.arm i).idx j ⟨u.1, geom.U_sub i u.2⟩) (p_i u) (q_i u)
    change _ = (if ∀ v : {v : Site D // v ∈ Λ}, (∀ k : Fin p, v.1 ∉ geom.U k) → p_cfg v = q_cfg v then
      ∏ k : Fin p,
        (if h : k = i then h ▸ M_str
         else (1 : Matrix (Config (geom.U k) d) (Config (geom.U k) d) ℂ))
          (fun u => p_cfg ⟨u.1, geom.U_sub k u.2⟩)
          (fun u => q_cfg ⟨u.1, geom.U_sub k u.2⟩)
      else 0)
    rw [if_pos hcond, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceDIte, M_str, of_apply]
    have hrest : ∏ k ∈ Finset.univ.erase i,
        (if h : k = i then h ▸ M_str
         else (1 : Matrix (Config (geom.U k) d) (Config (geom.U k) d) ℂ))
          (fun u => p_cfg ⟨u.1, geom.U_sub k u.2⟩)
          (fun u => q_cfg ⟨u.1, geom.U_sub k u.2⟩) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rw [dif_neg hki, one_apply]
      have heq_k : (fun u : {u // u ∈ geom.U k} => p_cfg ⟨u.1, geom.U_sub k u.2⟩) =
          (fun u : {u // u ∈ geom.U k} => q_cfg ⟨u.1, geom.U_sub k u.2⟩) := by
        funext u
        exact hall ⟨u.1, geom.U_sub k u.2⟩ (Finset.disjoint_left.mp (geom.U_disj hki) u.2)
      rw [if_pos heq_k]
    rw [hrest, mul_one]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : {v // v ∈ Λ} => v.1 ∈ geom.U i)]
    have hout : ∏ v ∈ Finset.univ.filter (fun v : {v // v ∈ Λ} => v.1 ∉ geom.U i),
        B.elem ((A.arm i).idx j v) (p_cfg v) (q_cfg v) = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      have hnot : v.1 ∉ geom.U i := (Finset.mem_filter.mp hv).2
      rw [hB0 v hnot, if_pos (hall v hnot)]
    rw [hout, mul_one]
    refine Finset.prod_bij
      (fun (v : {v // v ∈ Λ}) hv =>
        (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : {u // u ∈ geom.U i}))
      (fun _ _ => Finset.mem_univ _)
      (fun (a₁ : {v // v ∈ Λ}) _ (a₂ : {v // v ∈ Λ}) _ h =>
        Subtype.ext (congrArg (Subtype.val : {u // u ∈ geom.U i} → Site D) h))
      (fun u _ => ⟨⟨u.1, geom.U_sub i u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
      (fun _ _ => rfl)
  · push Not at hall
    obtain ⟨v₀, hv₀_not, hpq₀⟩ := hall
    have hprod0 : ∏ x : {x : Site D // x ∈ Λ},
        B.elem ((A.arm i).idx j x) (p_cfg x) (q_cfg x) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      rw [hB0 v₀ hv₀_not, if_neg hpq₀]
    rw [hprod0]
    symm
    let M_str : Matrix (Config (geom.U i) d) (Config (geom.U i) d) ℂ :=
      Matrix.of fun p_i q_i : Config (geom.U i) d =>
        ∏ u : {u : Site D // u ∈ geom.U i},
          B.elem ((A.arm i).idx j ⟨u.1, geom.U_sub i u.2⟩) (p_i u) (q_i u)
    change (if ∀ v : {v : Site D // v ∈ Λ}, (∀ k : Fin p, v.1 ∉ geom.U k) → p_cfg v = q_cfg v then
      ∏ k : Fin p,
        (if h : k = i then h ▸ M_str
         else (1 : Matrix (Config (geom.U k) d) (Config (geom.U k) d) ℂ))
          (fun u => p_cfg ⟨u.1, geom.U_sub k u.2⟩)
          (fun u => q_cfg ⟨u.1, geom.U_sub k u.2⟩)
      else 0) = 0
    by_cases hcond : ∀ v : {v : Site D // v ∈ Λ}, (∀ k : Fin p, v.1 ∉ geom.U k) → p_cfg v = q_cfg v
    · rw [if_pos hcond]
      obtain ⟨k, hk⟩ : ∃ k : Fin p, v₀.1 ∈ geom.U k := by
        by_contra hnone; push Not at hnone; exact hpq₀ (hcond v₀ hnone)
      have hki : k ≠ i := fun h => hv₀_not (h ▸ hk)
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [dif_neg hki, one_apply]
      have hneq_k : (fun u : {u // u ∈ geom.U k} => p_cfg ⟨u.1, geom.U_sub k u.2⟩) ≠
          (fun u : {u // u ∈ geom.U k} => q_cfg ⟨u.1, geom.U_sub k u.2⟩) :=
        fun heq_k => hpq₀ (congrFun heq_k ⟨v₀.1, hk⟩)
      rw [if_neg hneq_k]
    · rw [if_neg hcond]

lemma s8_armField_eq_sum_singleArm {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (hd : 2 ≤ d) (A : ArmCanonicalField geom B R_A L_max J_A)
    {A_U : Matrix (∀ i : Fin p, Config (geom.U i) d) (∀ i : Fin p, Config (geom.U i) d) ℂ}
    (hA_U : A.toMatrix = armEmbed geom A_U) :
    A_U = ∑ i : Fin p, s8_singleArmKron (fun k => Config (geom.U k) d) i (s8_armFieldLoc A i) := by
  apply s8_armEmbed_inj hd geom
  rw [← hA_U, ArmCanonicalField.toMatrix, s8_armEmbed_finset_sum]
  exact Finset.sum_congr rfl fun i _ => s8_armField_arm_eq_armEmbed A i

/-- Norm and shell-weight bounds for `tensorString`, `CanonicalField`, `ComplexCanonicalField`,
and `IsAdmissibleLineEvol`. -/
lemma s8_opNorm_le_hsNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    opNorm M ≤ hsNorm M := by
  rw [s8_opNorm_le_iff_sum M (s8_hsNorm_nonneg M), s8_hsNorm_sq,
    s8_trace_conjTranspose_mul_self_eq]
  intro v
  calc ∑ i : n, ‖(M *ᵥ v) i‖ ^ 2
      ≤ ∑ i : n, (∑ j : n, ‖M i j‖ ^ 2) * (∑ j : n, ‖v j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs : ‖∑ j : n, M i j * v j‖ ≤
            Real.sqrt (∑ j : n, ‖M i j‖ ^ 2) * Real.sqrt (∑ j : n, ‖v j‖ ^ 2) := by
          calc ‖∑ j : n, M i j * v j‖
              ≤ ∑ j : n, ‖M i j * v j‖ := norm_sum_le _ _
            _ = ∑ j : n, ‖M i j‖ * ‖v j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
            _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        exact hsq
    _ = (∑ i : n, ∑ j : n, ‖M i j‖ ^ 2) * ∑ j : n, ‖v j‖ ^ 2 := (Finset.sum_mul _ _ _).symm

lemma s8_siteBasis_opNorm_le {d : ℕ} (B : SiteBasis d) (a : Fin (d ^ 2)) :
    opNorm (B.elem a) ≤ Real.sqrt (d : ℝ) := by
  refine (s8_opNorm_le_hsNorm (B.elem a)).trans ?_
  unfold hsNorm
  rw [(B.elem_herm a).eq, B.orthonormal a a, if_pos rfl, Complex.natCast_re]

lemma s8_lattice_ball_card_le (D : ℕ) (z : Site D) (R : ℕ)
    (S : Finset (Site D)) (hS : ∀ x ∈ S, siteDist x z ≤ R) :
    S.card ≤ (2 * R + 1) ^ D := by
  let box : Finset (Site D) :=
    Fintype.piFinset fun k : Fin D => Finset.Icc (z k - (R : ℤ)) (z k + (R : ℤ))
  have hsub : S ⊆ box := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro k
    have hk : (x k - z k).natAbs ≤ R := by
      have h1 : (x k - z k).natAbs ≤ ∑ m : Fin D, (x m - z m).natAbs :=
        Finset.single_le_sum (f := fun m : Fin D => (x m - z m).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      exact h1.trans (hS x hx)
    have hkZ : |x k - z k| ≤ (R : ℤ) := by
      have := Int.ofNat_le.mpr hk
      rwa [Int.natCast_natAbs] at this
    rw [Finset.mem_Icc]
    rw [abs_le] at hkZ
    omega
  calc S.card ≤ box.card := Finset.card_le_card hsub
    _ = ∏ k : Fin D, (Finset.Icc (z k - (R : ℤ)) (z k + (R : ℤ))).card :=
        Fintype.card_piFinset _
    _ = ∏ _k : Fin D, (2 * R + 1) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Int.card_Icc]
        omega
    _ = (2 * R + 1) ^ D := by simp

def s8_singleSiteMat {D d : ℕ} {Λ : Finset (Site D)}
    (v : {v : Site D // v ∈ Λ}) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Config Λ d) (Config Λ d) ℂ :=
  fun p q =>
    if ∀ w : {w : Site D // w ∈ Λ}, w ≠ v → p w = q w then M (p v) (q v) else 0

lemma s8_singleSiteMat_opNorm_le {D d : ℕ} {Λ : Finset (Site D)}
    (v : {v : Site D // v ∈ Λ}) (M : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (s8_singleSiteMat v M) ≤ opNorm M := by
  let e : Fin d × ({w : {w : Site D // w ∈ Λ} // w ≠ v} → Fin d) ≃ Config Λ d :=
    { toFun := fun pr w => if h : w = v then pr.1 else pr.2 ⟨w, h⟩
      invFun := fun cfg => (cfg v, fun w => cfg w.1)
      left_inv := fun ⟨a, f⟩ => Prod.ext (by simp) (funext fun w => by simp [w.2])
      right_inv := fun cfg => funext fun w => by
        by_cases h : w = v
        · subst h; simp
        · simp [h] }
  have heq : s8_singleSiteMat v M =
      (M ⊗ₖ (1 : Matrix ({w : {w : Site D // w ∈ Λ} // w ≠ v} → Fin d) _ ℂ)).submatrix
        e.symm e.symm := by
    ext p q
    simp only [s8_singleSiteMat, submatrix_apply, kroneckerMap_apply, one_apply, e,
      Equiv.coe_fn_symm_mk]
    have hiff : (∀ w : {w : Site D // w ∈ Λ}, w ≠ v → p w = q w) ↔
        (fun w : {w : {w : Site D // w ∈ Λ} // w ≠ v} => p w.1) =
        (fun w : {w : {w : Site D // w ∈ Λ} // w ≠ v} => q w.1) :=
      ⟨fun h => funext fun w => h w.1 w.2, fun h w hw => congrFun h ⟨w, hw⟩⟩
    by_cases hc : ∀ w : {w : Site D // w ∈ Λ}, w ≠ v → p w = q w
    · rw [if_pos hc, if_pos (hiff.mp hc), mul_one]
    · rw [if_neg hc, if_neg (mt hiff.mpr hc), mul_zero]
  rw [heq, s8_opNorm_submatrix_equiv]
  exact s8_opNorm_kron_one M

lemma s8_tensorProd_subset_opNorm_le {D d : ℕ} {Λ : Finset (Site D)}
    (hd : 2 ≤ d) (K : ℝ) (hK1 : 1 ≤ K)
    (M : {x : Site D // x ∈ Λ} → Matrix (Fin d) (Fin d) ℂ)
    (T : Finset {x : Site D // x ∈ Λ})
    (hM_out : ∀ x, x ∉ T → M x = 1)
    (hM_in : ∀ x ∈ T, opNorm (M x) ≤ K) :
    opNorm (Matrix.of fun p q : Config Λ d => ∏ x ∈ Finset.univ, M x (p x) (q x)) ≤
      K ^ T.card := by
  have _ := hd
  induction T using Finset.induction_on generalizing M with
  | empty =>
    have h1 : (Matrix.of fun p q : Config Λ d => ∏ x ∈ Finset.univ, M x (p x) (q x)) = 1 := by
      ext p q
      simp only [of_apply, one_apply]
      have hall : ∀ x, M x = 1 := fun x => hM_out x (Finset.notMem_empty x)
      simp_rw [hall, one_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · rw [if_neg hpq]
        obtain ⟨x, hx⟩ : ∃ x, p x ≠ q x := by
          by_contra h; push Not at h; exact hpq (funext h)
        exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
    rw [h1, Finset.card_empty, pow_zero]
    exact s8_opNorm_one_le
  | insert v T hv ih =>
    let M' : {x : Site D // x ∈ Λ} → Matrix (Fin d) (Fin d) ℂ :=
      fun x => if x = v then 1 else M x
    have hfactor : (Matrix.of fun p q : Config Λ d => ∏ x ∈ Finset.univ, M x (p x) (q x)) =
        s8_singleSiteMat v (M v) *
          (Matrix.of fun p q : Config Λ d => ∏ x ∈ Finset.univ, M' x (p x) (q x)) := by
      ext p q
      simp only [Matrix.mul_apply, s8_singleSiteMat, of_apply]
      let r : Config Λ d := fun x => if x = v then q v else p x
      rw [Finset.sum_eq_single r]
      · have hcond : ∀ w : {w : Site D // w ∈ Λ}, w ≠ v → p w = r w :=
          fun w hw => by simp [r, hw]
        rw [if_pos hcond]
        have hr_v : r v = q v := by simp [r]
        rw [← Finset.mul_prod_erase (Finset.univ : Finset {x : Site D // x ∈ Λ})
              (fun x => M' x (r x) (q x)) (Finset.mem_univ v),
          ← Finset.mul_prod_erase (Finset.univ : Finset {x : Site D // x ∈ Λ})
              (fun x => M x (p x) (q x)) (Finset.mem_univ v)]
        have hM'v : M' v (r v) (q v) = 1 := by simp [M', hr_v]
        rw [hM'v, one_mul, hr_v]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxv : x ≠ v := Finset.ne_of_mem_erase hx
        simp [M', r, hxv]
      · intro s _ hs
        by_cases hcond : ∀ w : {w : Site D // w ∈ Λ}, w ≠ v → p w = s w
        · rw [if_pos hcond]
          have hsv : s v ≠ q v := by
            intro heq
            apply hs
            funext x
            by_cases hxv : x = v
            · subst hxv; simpa [r] using heq
            · simpa [r, hxv] using (hcond x hxv).symm
          have h0 : ∏ x : {x // x ∈ Λ}, M' x (s x) (q x) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
            simp [M', one_apply, hsv]
          rw [h0, mul_zero]
        · rw [if_neg hcond, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hfactor, Finset.card_insert_of_notMem hv, pow_succ']
    calc opNorm (s8_singleSiteMat v (M v) * _)
        ≤ opNorm (s8_singleSiteMat v (M v)) * opNorm _ := s8_opNorm_mul _ _
      _ ≤ K * K ^ T.card := by
          refine mul_le_mul ((s8_singleSiteMat_opNorm_le v (M v)).trans
            (hM_in v (Finset.mem_insert_self v T))) (ih M' ?_ ?_) (s8_opNorm_nonneg _)
            (zero_le_one.trans hK1)
          · intro x hx
            by_cases hxv : x = v
            · simp [M', hxv]
            · simp only [M', if_neg hxv]
              exact hM_out x (by simp [hxv, hx])
          · intro x hx
            have hxv : x ≠ v := fun h => hv (h ▸ hx)
            simp [M', hxv, hM_in x (Finset.mem_insert_of_mem hx)]

lemma s8_tensorString_opNorm_le {D d : ℕ} {Λ : Finset (Site D)}
    (B : SiteBasis d) (R_A : ℕ) (z : Site D) (s : StringIdx Λ d)
    (hrange : ∀ x ∈ stringSupp s, siteDist x z ≤ R_A) :
    opNorm (tensorString B s) ≤ (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D) := by
  let T : Finset {x : Site D // x ∈ Λ} := Finset.univ.filter fun x => (s x).val ≠ 0
  have hT_card : T.card ≤ (2 * R_A + 1) ^ D := by
    have hinj : ∀ a ∈ T, ∀ b ∈ T, (a : Site D) = (b : Site D) → a = b :=
      fun _ _ _ _ h => Subtype.ext h
    have himg : T.image Subtype.val = stringSupp s := rfl
    rw [← Finset.card_image_of_injOn hinj, himg]
    exact s8_lattice_ball_card_le D z R_A (stringSupp s) hrange
  have hK1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    have := B.hd; exact_mod_cast (show 1 ≤ d by omega)
  have h1 := s8_tensorProd_subset_opNorm_le B.hd (Real.sqrt (d : ℝ)) hK1
    (fun x => B.elem (s x)) T
    (fun x hx => by
      have h0 : (s x).val = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
      have hidx : s x = ⟨0, by have := B.hd; nlinarith⟩ := Fin.ext h0
      rw [hidx, B.elem_zero])
    (fun x _ => s8_siteBasis_opNorm_le B (s x))
  exact h1.trans (pow_le_pow_right₀ hK1 hT_card)

lemma s8_tensorString_supportedOn_ball {D d : ℕ} {Λ : Finset (Site D)}
    (B : SiteBasis d) (R_A : ℕ) (z : Site D) (s : StringIdx Λ d)
    (hrange : ∀ x ∈ stringSupp s, siteDist x z ≤ R_A) :
    SupportedOn (Λ.filter fun x => siteDist x z ≤ R_A) (tensorString B s) := by
  let S := Λ.filter fun x => siteDist x z ≤ R_A
  let O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ :=
    fun p_loc q_loc =>
      ∏ y : {y : Site D // y ∈ S ∩ Λ},
        B.elem (s ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (p_loc y) (q_loc y)
  refine ⟨O_loc, fun p q => ?_⟩
  have hout : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S →
      B.elem (s x) (p x) (q x) = if p x = q x then 1 else 0 := by
    intro x hx
    have h0 : (s x).val = 0 := by
      by_contra hne
      have hmem : x.1 ∈ stringSupp s :=
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩, rfl⟩
      exact hx (Finset.mem_filter.mpr ⟨x.2, hrange x.1 hmem⟩)
    have hidx : s x = ⟨0, by have := B.hd; nlinarith⟩ := Fin.ext h0
    rw [hidx, B.elem_zero, one_apply]
  by_cases hc : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [if_pos hc]
    unfold tensorString
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : {x // x ∈ Λ} => x.1 ∈ S)]
    have hprod_out : ∏ x ∈ Finset.univ.filter (fun x : {x // x ∈ Λ} => x.1 ∉ S),
        B.elem (s x) (p x) (q x) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hnot : x.1 ∉ S := (Finset.mem_filter.mp hx).2
      rw [hout x hnot, if_pos (hc x hnot)]
    rw [hprod_out, mul_one]
    refine Finset.prod_bij
      (fun (x : {x // x ∈ Λ}) hx =>
        (⟨x.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩⟩ : {y // y ∈ S ∩ Λ}))
      (fun _ _ => Finset.mem_univ _)
      (fun (a₁ : {x // x ∈ Λ}) _ (a₂ : {x // x ∈ Λ}) _ h =>
        Subtype.ext (congrArg (Subtype.val : {y // y ∈ S ∩ Λ} → Site D) h))
      (fun y _ => ⟨⟨y.1, (Finset.mem_inter.mp y.2).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp y.2).1⟩, rfl⟩)
      (fun _ _ => rfl)
  · rw [if_neg hc]
    push Not at hc
    obtain ⟨x₀, hx₀, hpq₀⟩ := hc
    refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
    rw [hout x₀ hx₀, if_neg hpq₀]

noncomputable def s8_strProfile (D d R_A : ℕ) (lam : ℝ) : ℝ :=
  (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D) * Real.exp (lam * (R_A : ℝ))

lemma s8_strProfile_pos (D d R_A : ℕ) (hd : 2 ≤ d) {lam : ℝ} (_hlam : 0 < lam) :
    0 < s8_strProfile D d R_A lam := by
  unfold s8_strProfile
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  positivity

lemma s8_complexGen_hasAllShellWeights {D d : ℕ} {Λ : Finset (Site D)}
    {B : SiteBasis d} {R_A : ℕ} (G : ComplexCanonicalField (Λ := Λ) B)
    (hR : G.maxRange ≤ R_A) :
    HasAllShellWeights G.center (fun j => ‖G.coeff j‖) (s8_strProfile D d R_A)
      (G.toMatrix - G.scalar • 1) := by
  intro lam _
  refine ⟨R_A, fun j k => if k.val = R_A then G.coeff j • tensorString B (G.idx j) else 0,
    ?_, ?_, ?_⟩
  · have hsub : G.toMatrix - G.scalar • 1 =
        ∑ j : Fin G.numStrings, G.coeff j • tensorString B (G.idx j) := by
      unfold ComplexCanonicalField.toMatrix; abel
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single ⟨R_A, Nat.lt_succ_self R_A⟩]
    · simp
    · intro k _ hk
      have hne : k.val ≠ R_A := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j k
    by_cases hk : k.val = R_A
    · simp only [hk, ↓reduceIte]
      obtain ⟨O_loc, hO_loc⟩ := s8_tensorString_supportedOn_ball B R_A (G.center j) (G.idx j)
        (fun x hx => (G.range_bound j x hx).trans hR)
      refine ⟨G.coeff j • O_loc, fun p q => ?_⟩
      simp only [Matrix.smul_apply, smul_eq_mul, hO_loc]
      split_ifs <;> simp
    · simp only [hk, ↓reduceIte]
      exact ⟨0, fun p q => by simp⟩
  · intro j k
    by_cases hk : k.val = R_A
    · simp only [hk, ↓reduceIte, s8_opNorm_smul]
      have hts := s8_tensorString_opNorm_le B R_A (G.center j) (G.idx j)
        (fun x hx => (G.range_bound j x hx).trans hR)
      unfold s8_strProfile
      have hexp : Real.exp (lam * (R_A : ℝ)) * Real.exp (-(lam * (R_A : ℝ))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc ‖G.coeff j‖ * opNorm (tensorString B (G.idx j))
          ≤ ‖G.coeff j‖ * (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D) :=
            mul_le_mul_of_nonneg_left hts (norm_nonneg _)
        _ = (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D) * Real.exp (lam * (R_A : ℝ)) *
              ‖G.coeff j‖ * Real.exp (-(lam * (R_A : ℝ))) := by
            calc ‖G.coeff j‖ * (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D)
                = (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D) * ‖G.coeff j‖ *
                    (Real.exp (lam * (R_A : ℝ)) * Real.exp (-(lam * (R_A : ℝ)))) := by
                    rw [hexp, mul_one]; ring
              _ = _ := by ring
    · simp only [hk, ↓reduceIte, s8_opNorm_zero]
      unfold s8_strProfile
      positivity

lemma s8_armLinearComb_hasAllShellWeights {D d p k R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (Ar : Fin k → ArmCanonicalField geom B R_A L_max J_A)
    (c : Fin k → ℂ) (b_scalar : ℂ) :
    let M := b_scalar • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) +
      ∑ r : Fin k, c r • (Ar r).toMatrix
    let a_tot : ℂ := b_scalar +
      ∑ r : Fin k, c r * ∑ i : Fin p, (((Ar r).arm i).scalar : ℂ)
    let J_idx := Σ p_ri : Fin k × Fin p, Fin ((Ar p_ri.1).arm p_ri.2).numStrings
    ∃ (centers : J_idx → Site D) (weights : J_idx → ℝ),
      (∀ idx, ∃ i : Fin p, centers idx ∈ geom.K i) ∧
      (∀ (x : Site D) (rad : ℕ),
        (Finset.univ.filter fun idx : J_idx => siteDist x (centers idx) = rad).card ≤
          k * p * L_max) ∧
      (∀ idx, 0 ≤ weights idx ∧ weights idx ≤ ‖c idx.1.1‖ * max J_A 0) ∧
      HasAllShellWeights centers weights (s8_strProfile D d R_A) (M - a_tot • 1) := by
  intro M a_tot J_idx
  let centers : J_idx → Site D := fun ⟨⟨r, i⟩, j⟩ => ((Ar r).arm i).center j
  let weights : J_idx → ℝ := fun ⟨⟨r, i⟩, j⟩ => ‖c r‖ * |((Ar r).arm i).coeff j|
  refine ⟨centers, weights, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨r, i⟩, j⟩
    exact ⟨i, (Ar r).arm_supp i j (((Ar r).arm i).center_mem j)⟩
  · intro x rad
    have hcard_eq : (Finset.univ.filter fun idx : J_idx => siteDist x (centers idx) = rad).card =
        ∑ r : Fin k, ∑ i : Fin p,
          (Finset.univ.filter fun j : Fin ((Ar r).arm i).numStrings =>
            siteDist x (((Ar r).arm i).center j) = rad).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [hcard_eq]
    calc ∑ r : Fin k, ∑ i : Fin p,
            (Finset.univ.filter fun j => siteDist x (((Ar r).arm i).center j) = rad).card
        ≤ ∑ _r : Fin k, ∑ _i : Fin p, L_max :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i _ => (Ar r).arm_level i x rad
      _ = k * p * L_max := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  · rintro ⟨⟨r, i⟩, j⟩
    exact ⟨by positivity, mul_le_mul_of_nonneg_left
      ((((Ar r).arm i).coeff_bound j).trans (((Ar r).arm_coeff i).trans (le_max_left J_A 0)))
      (norm_nonneg _)⟩
  · intro lam _
    refine ⟨R_A, fun idx m => if m.val = R_A then
        (c idx.1.1 * ((((Ar idx.1.1).arm idx.1.2).coeff idx.2 : ℝ) : ℂ)) •
          tensorString B (((Ar idx.1.1).arm idx.1.2).idx idx.2) else 0, ?_, ?_, ?_⟩
    · have hM_diff : M - a_tot • 1 =
          ∑ r : Fin k, ∑ i : Fin p, ∑ j : Fin ((Ar r).arm i).numStrings,
            (c r * ((((Ar r).arm i).coeff j : ℝ) : ℂ)) •
              tensorString B (((Ar r).arm i).idx j) := by
        dsimp only [M, a_tot, ArmCanonicalField.toMatrix, CanonicalField.toMatrix]
        simp only [add_smul, Finset.sum_smul, Finset.mul_sum, Finset.smul_sum, smul_add,
          smul_smul, Finset.sum_add_distrib]
        abel
      rw [hM_diff, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single ⟨R_A, Nat.lt_succ_self R_A⟩]
      · simp
      · intro m _ hm
        have hne : m.val ≠ R_A := fun h => hm (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨⟨r, i⟩, j⟩ m
      by_cases hm : m.val = R_A
      · simp only [hm, ↓reduceIte]
        obtain ⟨O_loc, hO_loc⟩ :=
          s8_tensorString_supportedOn_ball B R_A (((Ar r).arm i).center j) (((Ar r).arm i).idx j)
            (fun x hx => (((Ar r).arm i).range_bound j x hx).trans ((Ar r).arm_range i))
        refine ⟨(c r * ((((Ar r).arm i).coeff j : ℝ) : ℂ)) • O_loc, fun p_cfg q_cfg => ?_⟩
        simp only [Matrix.smul_apply, smul_eq_mul, hO_loc]
        split_ifs <;> ring
      · simp only [hm, ↓reduceIte]
        exact ⟨0, fun _ _ => by simp⟩
    · rintro ⟨⟨r, i⟩, j⟩ m
      by_cases hm : m.val = R_A
      · simp only [hm, ↓reduceIte, s8_opNorm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hts :=
          s8_tensorString_opNorm_le B R_A (((Ar r).arm i).center j) (((Ar r).arm i).idx j)
            (fun x hx => (((Ar r).arm i).range_bound j x hx).trans ((Ar r).arm_range i))
        unfold s8_strProfile
        have hexp : Real.exp (lam * (R_A : ℝ)) * Real.exp (-(lam * (R_A : ℝ))) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        dsimp only [weights]
        calc (‖c r‖ * |((Ar r).arm i).coeff j|) * opNorm (tensorString B (((Ar r).arm i).idx j))
            ≤ (‖c r‖ * |((Ar r).arm i).coeff j|) * (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D) :=
              mul_le_mul_of_nonneg_left hts (by positivity)
          _ = (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D) * Real.exp (lam * (R_A : ℝ)) *
                (‖c r‖ * |((Ar r).arm i).coeff j|) * Real.exp (-(lam * (R_A : ℝ))) := by
              calc (‖c r‖ * |((Ar r).arm i).coeff j|) * (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D)
                  = (Real.sqrt (d : ℝ)) ^ ((2 * R_A + 1) ^ D) *
                      (‖c r‖ * |((Ar r).arm i).coeff j|) *
                      (Real.exp (lam * (R_A : ℝ)) * Real.exp (-(lam * (R_A : ℝ)))) := by
                      rw [hexp, mul_one]; ring
                _ = _ := by ring
      · simp only [hm, ↓reduceIte, s8_opNorm_zero]
        unfold s8_strProfile weights
        positivity

lemma s8_isAdmissibleLineEvol_F {D d p R_A L_max m_tot L_evol : ℕ}
    {J_A J_evol : ℝ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {B : SiteBasis d}
    {mF : ℕ} (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B)
    (hmF : mF ≤ m_tot) (hL : L_max ≤ L_evol) (hJA : 0 ≤ J_A) (hJ : J_A ≤ J_evol)
    (hFgens : ∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) :
    IsAdmissibleLineEvol geom m_tot L_evol (s8_strProfile D d R_A) J_evol
      ((List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod) := by
  refine ⟨mF, hmF, fun r => (Fgens r).toMatrix, fun r => ?_, rfl⟩
  obtain ⟨hsupp, hrange, hcoeff, hlevel⟩ := hFgens r
  refine ⟨(Fgens r).scalar, Fin (Fgens r).numStrings, inferInstance,
    (Fgens r).center, fun j => ‖(Fgens r).coeff j‖, ?_, ?_, ?_,
    s8_complexGen_hasAllShellWeights (Fgens r) hrange⟩
  · intro j
    obtain ⟨i, hi⟩ := hsupp j
    exact ⟨i, hi ((Fgens r).center_mem j)⟩
  · intro x rad
    exact (hlevel x rad).trans hL
  · intro j
    have _ := hJA
    exact ⟨norm_nonneg _, (((Fgens r).coeff_bound j).trans hcoeff).trans hJ⟩

lemma s8_isAdmissibleLineEvol_cons_armComb {D d p k R_A L_max m_tot L_evol : ℕ}
    {J_A J_evol : ℝ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) {B : SiteBasis d}
    (Ar : Fin k → ArmCanonicalField geom B R_A L_max J_A)
    (c : Fin k → ℂ) (b_scalar : ℂ)
    {mF : ℕ} (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B)
    (hmF : mF + 1 ≤ m_tot) (hL1 : L_max ≤ L_evol) (hL2 : k * p * L_max ≤ L_evol)
    (hJA : 0 ≤ J_A) (hJ1 : J_A ≤ J_evol) (hJ2 : ∀ r, ‖c r‖ * J_A ≤ J_evol)
    (hFgens : ∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) :
    let M0 := b_scalar • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) +
      ∑ r : Fin k, c r • (Ar r).toMatrix
    IsAdmissibleLineEvol geom m_tot L_evol (s8_strProfile D d R_A) J_evol
      (NormedSpace.exp M0 * (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod) := by
  intro M0
  let gens : Fin (mF + 1) → Matrix (Config Λ d) (Config Λ d) ℂ :=
    Fin.cons M0 (fun r => (Fgens r).toMatrix)
  refine ⟨mF + 1, hmF, gens, ?_, ?_⟩
  · intro idx
    refine Fin.cases ?_ ?_ idx
    · dsimp only [gens, Fin.cons_zero]
      obtain ⟨centers, weights, hK, hlev, hw, hshell⟩ :=
        s8_armLinearComb_hasAllShellWeights Ar c b_scalar
      refine ⟨b_scalar + ∑ r : Fin k, c r * ∑ i : Fin p, (((Ar r).arm i).scalar : ℂ),
        _, inferInstance, centers, weights, hK, ?_, ?_, hshell⟩
      · intro x rad
        exact (hlev x rad).trans hL2
      · intro j
        refine ⟨(hw j).1, ?_⟩
        rw [max_eq_left hJA] at hw
        exact (hw j).2.trans (hJ2 j.1.1)
    · intro r
      dsimp only [gens, Fin.cons_succ]
      obtain ⟨hsupp, hrange, hcoeff, hlevel⟩ := hFgens r
      refine ⟨(Fgens r).scalar, Fin (Fgens r).numStrings, inferInstance,
        (Fgens r).center, fun j => ‖(Fgens r).coeff j‖, ?_, ?_, ?_,
        s8_complexGen_hasAllShellWeights (Fgens r) hrange⟩
      · intro j
        obtain ⟨i, hi⟩ := hsupp j
        exact ⟨i, hi ((Fgens r).center_mem j)⟩
      · intro x rad
        exact (hlevel x rad).trans hL1
      · intro j
        exact ⟨norm_nonneg _, (((Fgens r).coeff_bound j).trans hcoeff).trans hJ1⟩
  · rw [List.ofFn_succ, List.prod_cons]
    rfl

/-- Local tensor-string restriction on contact `geom.K i`. -/
def s8_tensorStringLocK {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (B : SiteBasis d) (i : Fin p) (s : StringIdx Λ d) :
    Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ :=
  fun p_i q_i =>
    ∏ u : {u : Site D // u ∈ geom.K i},
      B.elem (s ⟨u.1, s8_K_sub_Lambda geom i u.2⟩) (p_i u) (q_i u)

lemma s8_tensorString_eq_armEmbedK {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (B : SiteBasis d) (i : Fin p) (s : StringIdx Λ d)
    (hsupp : stringSupp s ⊆ geom.K i) :
    tensorString B s =
      armEmbedK geom (s8_singleArmKron (fun k => Config (geom.K k) d) i
        (s8_tensorStringLocK geom B i s)) := by
  ext p_cfg q_cfg
  have hzero_outside : ∀ v : {v : Site D // v ∈ Λ}, v.1 ∉ geom.K i → (s v).val = 0 := by
    intro v hv
    by_contra hne
    have hmem : v.1 ∈ stringSupp s :=
      Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩, rfl⟩
    exact hv (hsupp hmem)
  have hB0 : ∀ v : {v : Site D // v ∈ Λ}, v.1 ∉ geom.K i →
      B.elem (s v) (p_cfg v) (q_cfg v) = if p_cfg v = q_cfg v then 1 else 0 := by
    intro v hv
    have hidx : s v = ⟨0, by have := B.hd; nlinarith⟩ := Fin.ext (hzero_outside v hv)
    rw [hidx, B.elem_zero, one_apply]
  let M_str := s8_tensorStringLocK geom B i s
  change (∏ x : {x : Site D // x ∈ Λ}, B.elem (s x) (p_cfg x) (q_cfg x)) =
    (if ∀ v : {v : Site D // v ∈ Λ}, (∀ k : Fin p, v.1 ∉ geom.K k) → p_cfg v = q_cfg v then
      ∏ k : Fin p,
        (if h : k = i then h ▸ M_str
         else (1 : Matrix (Config (geom.K k) d) (Config (geom.K k) d) ℂ))
          (fun u => p_cfg ⟨u.1, geom.U_sub k (geom.K_sub k u.2)⟩)
          (fun u => q_cfg ⟨u.1, geom.U_sub k (geom.K_sub k u.2)⟩)
      else 0)
  by_cases hall : ∀ v : {v : Site D // v ∈ Λ}, v.1 ∉ geom.K i → p_cfg v = q_cfg v
  · have hcond : ∀ v : {v : Site D // v ∈ Λ}, (∀ k : Fin p, v.1 ∉ geom.K k) → p_cfg v = q_cfg v :=
      fun v hv => hall v (hv i)
    rw [if_pos hcond, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceDIte, M_str, s8_tensorStringLocK]
    have hrest : ∏ k ∈ Finset.univ.erase i,
        (if h : k = i then h ▸ M_str
         else (1 : Matrix (Config (geom.K k) d) (Config (geom.K k) d) ℂ))
          (fun u => p_cfg ⟨u.1, geom.U_sub k (geom.K_sub k u.2)⟩)
          (fun u => q_cfg ⟨u.1, geom.U_sub k (geom.K_sub k u.2)⟩) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rw [dif_neg hki, one_apply]
      have heq_k : (fun u : {u // u ∈ geom.K k} => p_cfg ⟨u.1, geom.U_sub k (geom.K_sub k u.2)⟩) =
          (fun u : {u // u ∈ geom.K k} => q_cfg ⟨u.1, geom.U_sub k (geom.K_sub k u.2)⟩) := by
        funext u
        exact hall ⟨u.1, geom.U_sub k (geom.K_sub k u.2)⟩
          (Finset.disjoint_left.mp (s8_K_disj geom hki) u.2)
      rw [if_pos heq_k]
    rw [hrest, mul_one]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun v : {v // v ∈ Λ} => v.1 ∈ geom.K i)]
    have hout : ∏ v ∈ Finset.univ.filter (fun v : {v // v ∈ Λ} => v.1 ∉ geom.K i),
        B.elem (s v) (p_cfg v) (q_cfg v) = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      have hnot : v.1 ∉ geom.K i := (Finset.mem_filter.mp hv).2
      rw [hB0 v hnot, if_pos (hall v hnot)]
    rw [hout, mul_one]
    refine Finset.prod_bij
      (fun (v : {v // v ∈ Λ}) hv =>
        (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : {u // u ∈ geom.K i}))
      (fun _ _ => Finset.mem_univ _)
      (fun (a₁ : {v // v ∈ Λ}) _ (a₂ : {v // v ∈ Λ}) _ h =>
        Subtype.ext (congrArg (Subtype.val : {u // u ∈ geom.K i} → Site D) h))
      (fun u _ => ⟨⟨u.1, s8_K_sub_Lambda geom i u.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
      (fun _ _ => rfl)
  · push Not at hall
    obtain ⟨v₀, hv₀_not, hpq₀⟩ := hall
    have hprod0 : ∏ x : {x : Site D // x ∈ Λ}, B.elem (s x) (p_cfg x) (q_cfg x) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      rw [hB0 v₀ hv₀_not, if_neg hpq₀]
    rw [hprod0]
    symm
    by_cases hcond : ∀ v : {v : Site D // v ∈ Λ}, (∀ k : Fin p, v.1 ∉ geom.K k) → p_cfg v = q_cfg v
    · rw [if_pos hcond]
      obtain ⟨k, hk⟩ : ∃ k : Fin p, v₀.1 ∈ geom.K k := by
        by_contra hnone; push Not at hnone; exact hpq₀ (hcond v₀ hnone)
      have hki : k ≠ i := fun h => hv₀_not (h ▸ hk)
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [dif_neg hki, one_apply]
      have hneq_k : (fun u : {u // u ∈ geom.K k} => p_cfg ⟨u.1, geom.U_sub k (geom.K_sub k u.2)⟩) ≠
          (fun u : {u // u ∈ geom.K k} => q_cfg ⟨u.1, geom.U_sub k (geom.K_sub k u.2)⟩) :=
        fun heq_k => hpq₀ (congrFun heq_k ⟨v₀.1, hk⟩)
      rw [if_neg hneq_k]
    · rw [if_neg hcond]

lemma s8_singleArmKron_finset_sum {p : ℕ} (α : Fin p → Type*)
    [∀ k, DecidableEq (α k)] (i : Fin p) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (α i) (α i) ℂ) :
    s8_singleArmKron α i (∑ j ∈ s, f j) = ∑ j ∈ s, s8_singleArmKron α i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [s8_singleArmKron_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, s8_singleArmKron_add, ih]

/-- Every `IsBoundedArmGen` generator `G` has `exp G.toMatrix = armEmbedK geom (kronPi G_K)` with
each `G_K i` invertible on `Config (geom.K i) d`. -/
lemma s8_boundedArmGen_exp_eq_armEmbedK {D d p R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} (hp : 1 ≤ p) (geom : ArmGeometry Λ p) {B : SiteBasis d}
    (G : ComplexCanonicalField (Λ := Λ) B) (hG : IsBoundedArmGen geom R_A L_max J_A G) :
    ∃ G_K : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ,
      (∀ i, IsUnit (G_K i)) ∧
      NormedSpace.exp G.toMatrix = armEmbedK geom (kronPi G_K) := by
  let α_K : Fin p → Type := fun k => Config (geom.K k) d
  let armOf : Fin G.numStrings → Fin p := fun j => Classical.choose (hG.1 j)
  have harmOf : ∀ j, stringSupp (G.idx j) ⊆ geom.K (armOf j) :=
    fun j => Classical.choose_spec (hG.1 j)
  let i₀ : Fin p := ⟨0, hp⟩
  let M_K : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ :=
    fun i =>
      (if i = i₀ then G.scalar • 1 else 0) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin G.numStrings => armOf j = i),
          G.coeff j • s8_tensorStringLocK geom B i (G.idx j)
  have hG_eq : G.toMatrix = armEmbedK geom (∑ i : Fin p, s8_singleArmKron α_K i (M_K i)) := by
    rw [s8_armEmbedK_finset_sum]
    have hsplit : ∀ i : Fin p,
        armEmbedK geom (s8_singleArmKron α_K i (M_K i)) =
          (if i = i₀ then G.scalar • 1 else 0) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin G.numStrings => armOf j = i),
              G.coeff j • tensorString B (G.idx j) := by
      intro i
      dsimp only [M_K]
      rw [s8_singleArmKron_add, s8_armEmbedK_add]
      congr 1
      · by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, ← s8_singleArmKron_smul, s8_singleArmKron_one,
            s8_armEmbedK_smul, s8_armEmbedK_one]
        · simp [hi, s8_singleArmKron_zero, s8_armEmbedK_zero]
      · rw [s8_singleArmKron_finset_sum, s8_armEmbedK_finset_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : armOf j = i := (Finset.mem_filter.mp hj).2
        rw [← s8_singleArmKron_smul, s8_armEmbedK_smul,
          ← s8_tensorString_eq_armEmbedK geom B i (G.idx j) (hji ▸ harmOf j)]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    unfold ComplexCanonicalField.toMatrix
    congr 1
    · rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  refine ⟨fun i => NormedSpace.exp (M_K i), fun i => Matrix.isUnit_exp _, ?_⟩
  rw [hG_eq, s8_armEmbedK_exp, s8_exp_sum_singleArmKron_any]

/-- Product of `exp (Fgens r).toMatrix` factors as `armEmbedK geom (kronPi F_K)` with each `F_K i`
invertible on `Config (geom.K i) d`. -/
lemma s8_fgens_prod_eq_armEmbedK {D d p R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} (hp : 1 ≤ p) (geom : ArmGeometry Λ p) {B : SiteBasis d}
    {mF : ℕ} (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B)
    (hFgens : ∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) :
    ∃ F_K : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ,
      (∀ i, IsUnit (F_K i)) ∧
      (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod =
        armEmbedK geom (kronPi F_K) := by
  induction mF with
  | zero =>
    refine ⟨fun _ => 1, fun _ => isUnit_one, ?_⟩
    simp [kronPi_one, s8_armEmbedK_one]
  | succ m ih =>
    obtain ⟨G0_K, hG0_unit, hG0_eq⟩ :=
      s8_boundedArmGen_exp_eq_armEmbedK hp geom (Fgens 0) (hFgens 0)
    obtain ⟨tail_K, htail_unit, htail_eq⟩ :=
      ih (fun r => Fgens r.succ) (fun r => hFgens r.succ)
    refine ⟨fun i => G0_K i * tail_K i, fun i => (hG0_unit i).mul (htail_unit i), ?_⟩
    rw [List.ofFn_succ, List.prod_cons, hG0_eq, htail_eq, ← s8_armEmbedK_mul, kronPi_mul]

/-- Any linear combination `b_scalar • 1 + ∑ r, c r • (Ar r).toMatrix` of `ArmCanonicalField`s has
exponential `armEmbedK geom (kronPi A_K)` with each `A_K i` invertible on `Config (geom.K i) d`. -/
lemma s8_armComb_exp_eq_armEmbedK {D d p k R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} (hp : 1 ≤ p) (geom : ArmGeometry Λ p) {B : SiteBasis d}
    (Ar : Fin k → ArmCanonicalField geom B R_A L_max J_A)
    (c : Fin k → ℂ) (b_scalar : ℂ) :
    ∃ A_K : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ,
      (∀ i, IsUnit (A_K i)) ∧
      NormedSpace.exp (b_scalar • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) +
        ∑ r : Fin k, c r • (Ar r).toMatrix) = armEmbedK geom (kronPi A_K) := by
  let α_K : Fin p → Type := fun m => Config (geom.K m) d
  let i₀ : Fin p := ⟨0, hp⟩
  let armFieldK (r : Fin k) (i : Fin p) : Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ :=
    ((((Ar r).arm i).scalar : ℝ) : ℂ) • 1 +
      ∑ j : Fin ((Ar r).arm i).numStrings,
        ((((Ar r).arm i).coeff j : ℝ) : ℂ) • s8_tensorStringLocK geom B i (((Ar r).arm i).idx j)
  have harm_eq : ∀ (r : Fin k) (i : Fin p),
      ((Ar r).arm i).toMatrix =
        armEmbedK geom (s8_singleArmKron α_K i (armFieldK r i)) := by
    intro r i
    unfold CanonicalField.toMatrix armFieldK
    rw [s8_singleArmKron_add, s8_armEmbedK_add, ← s8_singleArmKron_smul, s8_singleArmKron_one,
      s8_armEmbedK_smul, s8_armEmbedK_one, s8_singleArmKron_finset_sum, s8_armEmbedK_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← s8_singleArmKron_smul, s8_armEmbedK_smul,
      ← s8_tensorString_eq_armEmbedK geom B i (((Ar r).arm i).idx j) ((Ar r).arm_supp i j)]
  let M_K : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ :=
    fun i => (if i = i₀ then b_scalar • 1 else 0) + ∑ r : Fin k, c r • armFieldK r i
  have hM_eq : (b_scalar • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) +
      ∑ r : Fin k, c r • (Ar r).toMatrix) =
      armEmbedK geom (∑ i : Fin p, s8_singleArmKron α_K i (M_K i)) := by
    rw [s8_armEmbedK_finset_sum]
    have hsplit : ∀ i : Fin p,
        armEmbedK geom (s8_singleArmKron α_K i (M_K i)) =
          (if i = i₀ then b_scalar • 1 else 0) +
            ∑ r : Fin k, c r • ((Ar r).arm i).toMatrix := by
      intro i
      dsimp only [M_K]
      rw [s8_singleArmKron_add, s8_armEmbedK_add]
      congr 1
      · by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, ← s8_singleArmKron_smul, s8_singleArmKron_one,
            s8_armEmbedK_smul, s8_armEmbedK_one]
        · simp [hi, s8_singleArmKron_zero, s8_armEmbedK_zero]
      · rw [s8_singleArmKron_finset_sum, s8_armEmbedK_finset_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← s8_singleArmKron_smul, s8_armEmbedK_smul, ← harm_eq r i]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.smul_sum]
      rfl
  refine ⟨fun i => NormedSpace.exp (M_K i), fun i => Matrix.isUnit_exp _, ?_⟩
  rw [hM_eq, s8_armEmbedK_exp, s8_exp_sum_singleArmKron_any]

end LatticeEmbeddingsAndShells

section ProductFilterDoubledSep

lemma s8_localHam_isHermitian {D d : ℕ} {Λ : Finset (Site D)}
    (H : LocalHamiltonian (d := d) Λ) : H.total.IsHermitian := by
  unfold LocalHamiltonian.total
  exact s8_isHermitian_finset_sum _ _ fun k _ => H.term_herm k

lemma s8_unitary_mul_conjTranspose_of_conjTranspose_mul {n : Type*}
    [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    U * Uᴴ = 1 :=
  mul_eq_one_comm.mp hU

lemma s8_psdSqrt_gibbsState_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    psdSqrt (gibbsState H) =
      (((Real.sqrt (gibbsPartition H))⁻¹ : ℝ) : ℂ) •
        NormedSpace.exp ((-(1 / 2 : ℂ)) • H) := by
  have hZ := s8_gibbsPartition_pos hH
  obtain ⟨U, E, h1, h2, hA, -, -⟩ := s8_spec H hH
  have hgs : gibbsState H = s8_ud U (fun i => (gibbsPartition H)⁻¹ * Real.exp (-E i)) := by
    have hexpH : NormedSpace.exp (-H) = s8_ud U (fun i => Real.exp (-E i)) := by
      rw [hA, s8_ud_neg, s8_exp_ud h1 h2]
    unfold gibbsState
    rw [hexpH, s8_ud_smul]
  have hexp_half : NormedSpace.exp ((-(1 / 2 : ℂ)) • H) =
      s8_ud U (fun i => Real.exp (-(1 / 2 : ℝ) * E i)) := by
    have hsm : (-(1 / 2 : ℂ)) • H = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) • H := by norm_num
    rw [hsm, hA, s8_ud_smul, s8_exp_ud h1 h2]
  unfold psdSqrt
  rw [hgs, s8_cfc_ud h1 h2, hexp_half, s8_ud_smul]
  congr 1; funext i
  rw [Real.sqrt_mul (inv_nonneg.mpr hZ.le), Real.sqrt_inv]
  congr 1
  have hsq : Real.exp (-(1 / 2 : ℝ) * E i) * Real.exp (-(1 / 2 : ℝ) * E i) = Real.exp (-E i) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hsq, Real.sqrt_mul_self (Real.exp_pos _).le]

lemma s8_ballConj_psd_step {n : Type*} [Fintype n] [DecidableEq n]
    {G O R_full : Matrix n n ℂ} {k : ℝ}
    (hG_inv_mul : G⁻¹ * G = 1) (hR_mul_inv : R_full * R_full⁻¹ = 1)
    (hR_inv_mul : R_full⁻¹ * R_full = 1) (hR_herm : R_fullᴴ = R_full)
    (hR_inv_herm : (R_full⁻¹)ᴴ = R_full⁻¹) (hR_sq : R_full * R_full = Gᴴ * G)
    (hpsd1 : (((k ^ 2 : ℝ) : ℂ) • 1 - (G * O * G⁻¹)ᴴ * (G * O * G⁻¹)).PosSemidef) :
    (((k ^ 2 : ℝ) : ℂ) • 1 - (R_full * O * R_full⁻¹)ᴴ * (R_full * O * R_full⁻¹)).PosSemidef := by
  have hpsd2 := hpsd1.conjTranspose_mul_mul_same G
  have hMG : (G * O * G⁻¹) * G = G * O := by
    rw [Matrix.mul_assoc, hG_inv_mul, Matrix.mul_one]
  have hsimp2 : Gᴴ * (((k ^ 2 : ℝ) : ℂ) • 1 - (G * O * G⁻¹)ᴴ * (G * O * G⁻¹)) * G =
      ((k ^ 2 : ℝ) : ℂ) • (R_full * R_full) - Oᴴ * (R_full * R_full) * O := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← hR_sq]
    congr 1
    calc Gᴴ * ((G * O * G⁻¹)ᴴ * (G * O * G⁻¹)) * G
        = ((G * O * G⁻¹) * G)ᴴ * ((G * O * G⁻¹) * G) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (G * O)ᴴ * (G * O) := by rw [hMG]
      _ = Oᴴ * (Gᴴ * G) * O := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Oᴴ * (R_full * R_full) * O := by rw [hR_sq]
  rw [hsimp2] at hpsd2
  have hpsd3 := hpsd2.conjTranspose_mul_mul_same R_full⁻¹
  have hsimp3 : (R_full⁻¹)ᴴ *
      (((k ^ 2 : ℝ) : ℂ) • (R_full * R_full) - Oᴴ * (R_full * R_full) * O) * R_full⁻¹ =
      ((k ^ 2 : ℝ) : ℂ) • 1 - (R_full * O * R_full⁻¹)ᴴ * (R_full * O * R_full⁻¹) := by
    rw [hR_inv_herm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · congr 1
      calc R_full⁻¹ * (R_full * R_full) * R_full⁻¹
          = (R_full⁻¹ * R_full) * (R_full * R_full⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR_inv_mul, hR_mul_inv, Matrix.mul_one]
    · simp only [conjTranspose_mul, hR_herm, hR_inv_herm, Matrix.mul_assoc]
  rwa [hsimp3] at hpsd3

lemma s8_ballConj_inv_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {O R_full : Matrix n n ℂ} (hR_herm : R_fullᴴ = R_full)
    (hR_inv_herm : (R_full⁻¹)ᴴ = R_full⁻¹) :
    (R_full⁻¹ * O * R_full)ᴴ = R_full * Oᴴ * R_full⁻¹ := by
  simp only [conjTranspose_mul, hR_herm, hR_inv_herm, Matrix.mul_assoc]

lemma s8_trace_R_omega_eq {n : Type*} [Fintype n] [DecidableEq n]
    {R_full G Ω : Matrix n n ℂ} (hR_sq : R_full * R_full = Gᴴ * G) (hΩ_herm : Ωᴴ = Ω) :
    (R_full * (Ω * Ω) * R_full).trace = ((G * Ω)ᴴ * (G * Ω)).trace := by
  calc (R_full * (Ω * Ω) * R_full).trace
      = ((R_full * Ω) * (Ω * R_full)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Ω * R_full) * (R_full * Ω)).trace := trace_mul_comm _ _
    _ = (Ω * (R_full * R_full) * Ω).trace := by simp only [Matrix.mul_assoc]
    _ = (Ω * (Gᴴ * G) * Ω).trace := by rw [hR_sq]
    _ = ((G * Ω)ᴴ * (G * Ω)).trace := by
          simp only [conjTranspose_mul, hΩ_herm, Matrix.mul_assoc]

/-- Ball-conjugation inheritance from `G` to `R_full` when `R_full` is Hermitian, invertible, and
`R_full * R_full = Gᴴ * G`. -/
lemma s8_satisfiesBallConj_of_sq_eq {D d : ℕ} {Λ : Finset (Site D)}
    {C_ball : ℝ} {G R_full : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hG : SatisfiesBallConj C_ball G) (hR_unit : IsUnit R_full) (hR_herm : R_full.IsHermitian)
    (hR_sq : R_full * R_full = Gᴴ * G) :
    SatisfiesBallConj C_ball R_full := by
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.1
  have hG_inv_mul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_det
  have hR_det : IsUnit R_full.det := (Matrix.isUnit_iff_isUnit_det R_full).mp hR_unit
  have hR_mul_inv : R_full * R_full⁻¹ = 1 := Matrix.mul_nonsing_inv R_full hR_det
  have hR_inv_mul : R_full⁻¹ * R_full = 1 := Matrix.nonsing_inv_mul R_full hR_det
  have hR_inv_herm : (R_full⁻¹)ᴴ = R_full⁻¹ := hR_herm.inv.eq
  have hleft : ∀ (x : Site D) (r : ℕ) (O : Matrix (Config Λ d) (Config Λ d) ℂ),
      SupportedOn (Λ.filter fun y => siteDist y x ≤ r) O →
      opNorm (R_full * O * R_full⁻¹) ≤ Real.exp (C_ball * (1 + (r : ℝ))) * opNorm O := by
    intro x r O hO
    let k : ℝ := Real.exp (C_ball * (1 + (r : ℝ))) * opNorm O
    have hk : 0 ≤ k := mul_nonneg (Real.exp_pos _).le (s8_opNorm_nonneg O)
    have hGO : opNorm (G * O * G⁻¹) ≤ k := (hG.2 x r O hO).1
    have hpsd1 : (((k ^ 2 : ℝ) : ℂ) • 1 - (G * O * G⁻¹)ᴴ * (G * O * G⁻¹)).PosSemidef :=
      (s8_opNorm_le_iff_psd (G * O * G⁻¹) hk).mp hGO
    exact (s8_opNorm_le_iff_psd (R_full * O * R_full⁻¹) hk).mpr
      (s8_ballConj_psd_step hG_inv_mul hR_mul_inv hR_inv_mul hR_herm.eq hR_inv_herm hR_sq hpsd1)
  refine ⟨hR_unit, fun x r O hO => ⟨hleft x r O hO, ?_⟩⟩
  calc opNorm (R_full⁻¹ * O * R_full)
      = opNorm (R_full⁻¹ * O * R_full)ᴴ := (s8_opNorm_conjTranspose _).symm
    _ = opNorm (R_full * Oᴴ * R_full⁻¹) :=
        congrArg opNorm (s8_ballConj_inv_conjTranspose hR_herm.eq hR_inv_herm)
    _ ≤ Real.exp (C_ball * (1 + (r : ℝ))) * opNorm Oᴴ :=
        hleft x r Oᴴ (s8_supportedOn_conjTranspose hO)
    _ = Real.exp (C_ball * (1 + (r : ℝ))) * opNorm O := by rw [s8_opNorm_conjTranspose]

/-- Section 8.4 Local Lemma (`doubled_sep_of_admissible_product_filter`):
for an admissible contact-product line evolution `G = armEmbedK geom (kronPi G_i)` (`G_i` invertible
on `Config (geom.K i) d`) with `hsNorm (G * Ω) ^ 2 = 1`, `doubledArmMarginalPlus geom (G * Ω)` is
within `C_doub * e^{-c_2 g}` in trace norm of a separable state in `SepStateP`. -/
theorem doubled_sep_of_admissible_product_filter
    (D d p R_H maxDeg m_tot L_evol : ℕ) (J_H C_geom J_evol : ℝ)
    (hd : 2 ≤ d) (hJ_evol : 0 ≤ J_evol)
    (genProfile : ℝ → ℝ) (hgen : ∀ lam, 0 < lam → 0 < genProfile lam)
    (hLoc : GoILocalityInputs D d p R_H maxDeg m_tot J_H)
    (hGibbs : GoIDoubledGibbsInputs D d p R_H maxDeg J_H C_geom) :
    ∃ c_star C_doub c_2 : ℝ, 0 < c_star ∧ 0 < C_doub ∧ 0 < c_2 ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ) (geom : ArmGeometry Λ p)
        (G_i : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        geom.IsAdmissibleGeom c_star C_geom →
        (∀ i, IsUnit (G_i i)) →
        let G := armEmbedK geom (kronPi G_i)
        let Ω := psdSqrt (gibbsState H.total)
        IsAdmissibleLineEvol geom m_tot L_evol genProfile J_evol G →
        hsNorm (G * Ω) ^ 2 = 1 →
        ∃ σ ∈ SepStateP (fun i => Config (geom.Uplus i) d × Config (geom.Uplus i) d),
          traceNorm (doubledArmMarginalPlus geom (G * Ω) - σ) ≤
            C_doub * Real.exp (-(c_2 * geom.g)) := by
  obtain ⟨C_ball, _, hC_ball, _, hLem32⟩ :=
    hLoc.lem_3_2_conj L_evol J_evol genProfile genProfile hJ_evol hgen hgen
  obtain ⟨c_star, hc_star, ⟨C_split, c_split, hC_split, hc_split, hSplitApp⟩,
    ⟨C_sep, c_sep, hC_sep, hc_sep, hDoubGibbs⟩⟩ :=
    hGibbs.exists_threshold C_ball hC_ball
  let C_doub : ℝ := 2 * (C_split + Real.sqrt (2 * C_split)) + C_sep
  let c_2 : ℝ := min (c_split / 2) c_sep
  have hC_doub : 0 < C_doub := by positivity
  have hc_2 : 0 < c_2 := lt_min (by positivity) hc_sep
  refine ⟨c_star, C_doub, c_2, hc_star, hC_doub, hc_2, ?_⟩
  intro Λ H geom G_i hHr hHs hHd hGeom hGi_unit G Ω hG_adm hGΩ_sq
  have : Nonempty (Config Λ d) := s8_config_nonempty hd Λ
  have hH_herm : H.total.IsHermitian := s8_localHam_isHermitian H
  have hGΩ_norm : hsNorm (G * Ω) = 1 := by
    nlinarith [s8_hsNorm_nonneg (G * Ω), hGΩ_sq]
  -- 1. Contact-wise polar decomposition G_i = U_i * R_i
  let R_i : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ :=
    fun i => psdSqrt ((G_i i)ᴴ * G_i i)
  have hGG_pd : ∀ i, ((G_i i)ᴴ * G_i i).PosDef := fun i => by
    have hpsd := posSemidef_conjTranspose_mul_self (G_i i)
    have hdet : IsUnit (G_i i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hGi_unit i)
    have hGstar_unit : IsUnit (G_i i)ᴴ := by
      rw [Matrix.isUnit_iff_isUnit_det, det_conjTranspose]
      exact hdet.star
    exact hpsd.posDef_iff_isUnit.mpr (hGstar_unit.mul (hGi_unit i))
  have hRi_pd : ∀ i, (R_i i).PosDef := fun i => by
    obtain ⟨V, lam, hV1, hV2, hspec, hcfc, -⟩ :=
      s8_spec _ (hGG_pd i).isHermitian
    have hlam_pos : ∀ x, 0 < lam x := s8_ud_pos_of_pd hV2 (hspec ▸ hGG_pd i)
    change (psdSqrt ((G_i i)ᴴ * G_i i)).PosDef
    rw [psdSqrt, hcfc Real.sqrt]
    exact s8_ud_pd hV1 fun x => Real.sqrt_pos.mpr (hlam_pos x)
  have hRi_sq : ∀ i, R_i i * R_i i = (G_i i)ᴴ * G_i i := fun i => by
    dsimp only [R_i]
    rw [p1_sqrt (hGG_pd i).posSemidef]
    exact CFC.sqrt_mul_sqrt_self _ (hGG_pd i).posSemidef.nonneg
  have hRi_herm : ∀ i, (R_i i).IsHermitian := fun i => (hRi_pd i).isHermitian
  have hRi_det : ∀ i, IsUnit (R_i i).det := fun i =>
    (Matrix.isUnit_iff_isUnit_det _).mp (hRi_pd i).isUnit
  let U_i : ∀ i : Fin p, Matrix (Config (geom.K i) d) (Config (geom.K i) d) ℂ :=
    fun i => G_i i * (R_i i)⁻¹
  have hUi_star_mul : ∀ i, (U_i i)ᴴ * U_i i = 1 := fun i => by
    have hinv_herm : ((R_i i)⁻¹)ᴴ = (R_i i)⁻¹ := (hRi_herm i).inv.eq
    calc (U_i i)ᴴ * U_i i
        = ((R_i i)⁻¹)ᴴ * ((G_i i)ᴴ * G_i i) * (R_i i)⁻¹ := by
            simp only [U_i, conjTranspose_mul, Matrix.mul_assoc]
      _ = (R_i i)⁻¹ * (R_i i * R_i i) * (R_i i)⁻¹ := by rw [hinv_herm, hRi_sq i]
      _ = ((R_i i)⁻¹ * R_i i) * (R_i i * (R_i i)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ (hRi_det i), Matrix.mul_nonsing_inv _ (hRi_det i),
            Matrix.mul_one]
  have hUi_mul_star : ∀ i, U_i i * (U_i i)ᴴ = 1 := fun i =>
    s8_unitary_mul_conjTranspose_of_conjTranspose_mul (hUi_star_mul i)
  have hUi_Ri : ∀ i, U_i i * R_i i = G_i i := fun i => by
    dsimp only [U_i]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hRi_det i), Matrix.mul_one]
  let R_full : Matrix (Config Λ d) (Config Λ d) ℂ := armEmbedK geom (kronPi R_i)
  let U_full : Matrix (Config Λ d) (Config Λ d) ℂ := armEmbedK geom (kronPi U_i)
  have hUR_eq_G : U_full * R_full = G := by
    dsimp only [U_full, R_full, G]
    rw [← s8_armEmbedK_mul, kronPi_mul]
    congr 2; funext i; exact hUi_Ri i
  have hUfull_star_mul : U_fullᴴ * U_full = 1 := by
    dsimp only [U_full]
    rw [s8_armEmbedK_conjTranspose, ← s8_armEmbedK_mul, kronPi_conjTranspose, kronPi_mul]
    have : (fun i => (U_i i)ᴴ * U_i i) = fun _ => 1 := funext hUi_star_mul
    rw [this, kronPi_one, s8_armEmbedK_one]
  have hRfull_herm : R_full.IsHermitian := by
    dsimp only [R_full]
    unfold Matrix.IsHermitian
    rw [s8_armEmbedK_conjTranspose, kronPi_conjTranspose]
    congr 2; funext i; exact (hRi_herm i).eq
  have hRfull_sq : R_full * R_full = Gᴴ * G := by
    dsimp only [R_full, G]
    rw [← s8_armEmbedK_mul, kronPi_mul, s8_armEmbedK_conjTranspose, ← s8_armEmbedK_mul,
      kronPi_conjTranspose, kronPi_mul]
    congr 2; funext i; exact hRi_sq i
  have hRfull_inv_exists : armEmbedK geom (kronPi fun i => (R_i i)⁻¹) * R_full = 1 ∧
      R_full * armEmbedK geom (kronPi fun i => (R_i i)⁻¹) = 1 := by
    constructor
    · dsimp only [R_full]
      rw [← s8_armEmbedK_mul, kronPi_mul]
      have : (fun i => (R_i i)⁻¹ * R_i i) = fun _ => 1 :=
        funext fun i => Matrix.nonsing_inv_mul _ (hRi_det i)
      rw [this, kronPi_one, s8_armEmbedK_one]
    · dsimp only [R_full]
      rw [← s8_armEmbedK_mul, kronPi_mul]
      have : (fun i => R_i i * (R_i i)⁻¹) = fun _ => 1 :=
        funext fun i => Matrix.mul_nonsing_inv _ (hRi_det i)
      rw [this, kronPi_one, s8_armEmbedK_one]
  have hRfull_unit : IsUnit R_full :=
    isUnit_iff_exists.mpr ⟨_, hRfull_inv_exists.2, hRfull_inv_exists.1⟩
  have hRfull_det : IsUnit R_full.det := (Matrix.isUnit_iff_isUnit_det _).mp hRfull_unit
  -- 2. Ball-conjugation bound for R_full
  have hBallG : SatisfiesBallConj C_ball G :=
    (hLem32 geom (fun _ : Unit => fun _ => 0) (fun _ => 0) 0 G hG_adm).1
  have hBallR : SatisfiesBallConj C_ball R_full :=
    s8_satisfiesBallConj_of_sq_eq hBallG hRfull_unit hRfull_herm hRfull_sq
  -- 3. Apply thm_7_1_split
  obtain ⟨V_i, P_i, hVi, hPi_unit, hSplit_bd⟩ :=
    hSplitApp H geom hHr hHs hHd hGeom R_i hRi_pd hBallR
  let M_exp : Matrix (Config Λ d) (Config Λ d) ℂ :=
    R_full * NormedSpace.exp (-H.total) * R_full
  let H' : Matrix (Config Λ d) (Config Λ d) ℂ := -cfc Real.log M_exp
  let V_corr : Matrix (Config Λ d) (Config Λ d) ℂ := H' - H.total
  let P_corr : Matrix (Config Λ d) (Config Λ d) ℂ :=
    NormedSpace.exp ((-(1 / 2 : ℂ)) • H') * R_full⁻¹ * NormedSpace.exp ((1 / 2 : ℂ) • H.total)
  let P_L : Matrix (Config Λ d) (Config Λ d) ℂ := armEmbedPlus geom (kronPi P_i)
  -- 4. Verify R_full * Ω = psdSqrt (gibbsState H') * P_corr and Z(H') = Z(H)
  have hexpH_pd : (NormedSpace.exp (-H.total)).PosDef := by
    obtain ⟨W, E, hW1, hW2, hH_eq, -, -⟩ := s8_spec H.total hH_herm
    rw [hH_eq, s8_ud_neg, s8_exp_ud hW1 hW2]
    exact s8_ud_pd hW1 fun _ => Real.exp_pos _
  have hM_pd : M_exp.PosDef := by
    dsimp only [M_exp]
    have h1 := hexpH_pd.conjTranspose_mul_mul_same
      (s8_mulVec_inj_of_left_inv (Matrix.nonsing_inv_mul R_full hRfull_det))
    rwa [hRfull_herm.eq] at h1
  obtain ⟨W_M, m_eig, hWM1, hWM2, hM_eq, hM_cfc, -⟩ := s8_spec M_exp hM_pd.isHermitian
  have hm_pos : ∀ x, 0 < m_eig x := s8_ud_pos_of_pd hWM2 (hM_eq ▸ hM_pd)
  have hH'_herm : H'.IsHermitian := by
    dsimp only [H']
    rw [hM_cfc Real.log, s8_ud_neg]
    exact s8_ud_conjTranspose W_M _
  have hexp_neg_H' : NormedSpace.exp (-H') = M_exp := by
    dsimp only [H']
    rw [neg_neg, hM_cfc Real.log, s8_exp_ud hWM1 hWM2]
    conv_rhs => rw [hM_eq]
    congr 1; funext x; exact Real.exp_log (hm_pos x)
  have hexp_half_H' : NormedSpace.exp ((-(1 / 2 : ℂ)) • H') *
      NormedSpace.exp ((-(1 / 2 : ℂ)) • H') = M_exp := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    have : (-(1 / 2 : ℂ)) + (-(1 / 2 : ℂ)) = -1 := by norm_num
    rw [this, neg_one_smul, hexp_neg_H']
  have hexp_H_cancel : NormedSpace.exp (-H.total) * NormedSpace.exp ((1 / 2 : ℂ) • H.total) =
      NormedSpace.exp ((-(1 / 2 : ℂ)) • H.total) := by
    have h1 : -H.total = (-1 : ℂ) • H.total := (neg_one_smul ℂ H.total).symm
    rw [h1, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl H.total).smul_left _).smul_right _), ← add_smul]
    congr 2; norm_num
  have hPcorr_id : NormedSpace.exp ((-(1 / 2 : ℂ)) • H') * P_corr =
      R_full * NormedSpace.exp ((-(1 / 2 : ℂ)) • H.total) := by
    dsimp only [P_corr]
    calc NormedSpace.exp ((-(1 / 2 : ℂ)) • H') *
          (NormedSpace.exp ((-(1 / 2 : ℂ)) • H') * R_full⁻¹ *
            NormedSpace.exp ((1 / 2 : ℂ) • H.total))
        = (NormedSpace.exp ((-(1 / 2 : ℂ)) • H') * NormedSpace.exp ((-(1 / 2 : ℂ)) • H')) *
            R_full⁻¹ * NormedSpace.exp ((1 / 2 : ℂ) • H.total) := by
            simp only [Matrix.mul_assoc]
      _ = M_exp * R_full⁻¹ * NormedSpace.exp ((1 / 2 : ℂ) • H.total) := by rw [hexp_half_H']
      _ = R_full * NormedSpace.exp (-H.total) * (R_full * R_full⁻¹) *
            NormedSpace.exp ((1 / 2 : ℂ) • H.total) := by
            dsimp only [M_exp]; simp only [Matrix.mul_assoc]
      _ = R_full * (NormedSpace.exp (-H.total) * NormedSpace.exp ((1 / 2 : ℂ) • H.total)) := by
            rw [Matrix.mul_nonsing_inv R_full hRfull_det, Matrix.mul_one, Matrix.mul_assoc]
      _ = R_full * NormedSpace.exp ((-(1 / 2 : ℂ)) • H.total) := by rw [hexp_H_cancel]
  have hΩ_herm : Ω.IsHermitian := by
    dsimp only [Ω]
    rw [p1_sqrt (s8_gibbsState_isState hH_herm).1]
    exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hΩ_sq : Ω * Ω = gibbsState H.total := by
    dsimp only [Ω]
    rw [p1_sqrt (s8_gibbsState_isState hH_herm).1]
    exact CFC.sqrt_mul_sqrt_self _ (s8_gibbsState_isState hH_herm).1.nonneg
  have hZH_eq : gibbsPartition H' = gibbsPartition H.total := by
    have hZH_pos := s8_gibbsPartition_pos hH_herm
    unfold gibbsPartition
    rw [hexp_neg_H']
    dsimp only [M_exp]
    have hexp_as_Ω : NormedSpace.exp (-H.total) =
        ((gibbsPartition H.total : ℝ) : ℂ) • (Ω * Ω) := by
      rw [hΩ_sq]; unfold gibbsState
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hZH_pos.ne', Complex.ofReal_one,
        one_smul]
    have htr1 : (R_full * (((gibbsPartition H.total : ℝ) : ℂ) • (Ω * Ω)) * R_full).trace.re =
        gibbsPartition H.total * ((G * Ω)ᴴ * (G * Ω)).trace.re := by
      rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        s8_trace_R_omega_eq hRfull_sq hΩ_herm.eq]
    calc (R_full * NormedSpace.exp (-H.total) * R_full).trace.re
        = (R_full * (((gibbsPartition H.total : ℝ) : ℂ) • (Ω * Ω)) * R_full).trace.re := by
            conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [hexp_as_Ω]
      _ = gibbsPartition H.total * ((G * Ω)ᴴ * (G * Ω)).trace.re := htr1
      _ = gibbsPartition H.total := by
            rw [← s8_hsNorm_sq (G * Ω), hGΩ_sq, mul_one]
  let γ_exact := gibbsState H'
  have hRΩ_eq : R_full * Ω = psdSqrt γ_exact * P_corr := by
    dsimp only [γ_exact, Ω]
    rw [s8_psdSqrt_gibbsState_eq hH'_herm, s8_psdSqrt_gibbsState_eq hH_herm, hZH_eq,
      Matrix.smul_mul, Matrix.mul_smul, hPcorr_id]
  -- 5. Bound hsNorm (G * Ω - U_full * psdSqrt γ' * P_L)
  let V_L : Matrix (Config Λ d) (Config Λ d) ℂ := ∑ i : Fin p, V_i i
  have hHL_herm : (H.total + V_L).IsHermitian :=
    hH_herm.add (s8_isHermitian_finset_sum _ _ fun i _ => (hVi i).1)
  let γ' := gibbsState (H.total + V_L)
  have hPL_star_mul : P_Lᴴ * P_L = 1 := by
    dsimp only [P_L]
    rw [s8_armEmbedPlus_conjTranspose, ← s8_armEmbedPlus_mul, kronPi_conjTranspose, kronPi_mul]
    have : (fun i => (P_i i)ᴴ * P_i i) = fun _ => 1 := funext hPi_unit
    rw [this, kronPi_one, s8_armEmbedPlus_one]
  have hPL_mul_star : P_L * P_Lᴴ = 1 :=
    s8_unitary_mul_conjTranspose_of_conjTranspose_mul hPL_star_mul
  have hγ_exact_state : IsState γ_exact := s8_gibbsState_isState hH'_herm
  have hγ'_state : IsState γ' := s8_gibbsState_isState hHL_herm
  have hγ'_pd : γ'.PosDef := s8_gibbsState_posDef hHL_herm
  have hhs_γ_exact : hsNorm (psdSqrt γ_exact) = 1 := by
    have h1 : hsNorm (psdSqrt γ_exact) ^ 2 = 1 := by
      rw [s8_hsNorm_sq]
      have hs_cfc : psdSqrt γ_exact = CFC.sqrt γ_exact := p1_sqrt hγ_exact_state.1
      have hs_herm : (psdSqrt γ_exact).IsHermitian := by
        rw [hs_cfc]; exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
      have hs_sq : psdSqrt γ_exact * psdSqrt γ_exact = γ_exact := by
        rw [hs_cfc]; exact CFC.sqrt_mul_sqrt_self _ hγ_exact_state.1.nonneg
      rw [hs_herm.eq, hs_sq, hγ_exact_state.2]; simp
    nlinarith [s8_hsNorm_nonneg (psdSqrt γ_exact), h1]
  have hhs_γ' : hsNorm (psdSqrt γ') = 1 := by
    have h1 : hsNorm (psdSqrt γ') ^ 2 = 1 := by
      rw [s8_hsNorm_sq]
      have hs_cfc : psdSqrt γ' = CFC.sqrt γ' := p1_sqrt hγ'_state.1
      have hs_herm : (psdSqrt γ').IsHermitian := by
        rw [hs_cfc]; exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
      have hs_sq : psdSqrt γ' * psdSqrt γ' = γ' := by
        rw [hs_cfc]; exact CFC.sqrt_mul_sqrt_self _ hγ'_state.1.nonneg
      rw [hs_herm.eq, hs_sq, hγ'_state.2]; simp
    nlinarith [s8_hsNorm_nonneg (psdSqrt γ'), h1]
  have hV_diff_bd : opNorm (V_corr - V_L) ≤ C_split * Real.exp (-(c_split * geom.g)) :=
    (le_add_of_nonneg_right (s8_opNorm_nonneg (P_corr - P_L))).trans hSplit_bd
  have hP_diff_bd : opNorm (P_corr - P_L) ≤ C_split * Real.exp (-(c_split * geom.g)) :=
    (le_add_of_nonneg_left (s8_opNorm_nonneg (V_corr - V_L))).trans hSplit_bd
  have hrelEnt_bd : quantumRelativeEntropy γ_exact γ' ≤
      2 * C_split * Real.exp (-(c_split * geom.g)) := by
    have hHdiff : H' - (H.total + V_L) = V_corr - V_L := by dsimp only [V_corr]; abel
    calc quantumRelativeEntropy γ_exact γ'
        ≤ 2 * opNorm (H' - (H.total + V_L)) := s8_gibbs_relEnt_le hH'_herm hHL_herm
      _ = 2 * opNorm (V_corr - V_L) := by rw [hHdiff]
      _ ≤ 2 * (C_split * Real.exp (-(c_split * geom.g))) :=
          mul_le_mul_of_nonneg_left hV_diff_bd zero_le_two
      _ = 2 * C_split * Real.exp (-(c_split * geom.g)) := by ring
  have hsqrt_diff : hsNorm (psdSqrt γ_exact - psdSqrt γ') ≤
      Real.sqrt (2 * C_split) * Real.exp (-(c_split / 2 * geom.g)) := by
    have h1 := Real.sqrt_le_sqrt
      ((s8_hsNorm_psdSqrt_sub_sq_le_relEnt hγ_exact_state hγ'_state hγ'_pd).trans hrelEnt_bd)
    rw [Real.sqrt_sq (s8_hsNorm_nonneg _), Real.sqrt_mul (by positivity)] at h1
    have hexp_sq : Real.sqrt (Real.exp (-(c_split * geom.g))) =
        Real.exp (-(c_split / 2 * geom.g)) := by
      have : -(c_split * geom.g) = -(c_split / 2 * geom.g) + -(c_split / 2 * geom.g) := by ring
      rw [this, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    rwa [hexp_sq] at h1
  let Ψ₂ : Matrix (Config Λ d) (Config Λ d) ℂ := U_full * psdSqrt γ' * P_L
  have hhs_Ψ₂ : hsNorm Ψ₂ = 1 := by
    dsimp only [Ψ₂]
    rw [s8_hsNorm_unitary_right hPL_mul_star, s8_hsNorm_unitary_left hUfull_star_mul, hhs_γ']
  have hhs_diff : hsNorm (G * Ω - Ψ₂) ≤
      (C_split + Real.sqrt (2 * C_split)) * Real.exp (-(c_split / 2 * geom.g)) := by
    have hfactor : G * Ω - Ψ₂ =
        U_full * (psdSqrt γ_exact * (P_corr - P_L) + (psdSqrt γ_exact - psdSqrt γ') * P_L) := by
      dsimp only [Ψ₂]
      rw [← hUR_eq_G, Matrix.mul_assoc U_full R_full Ω, hRΩ_eq]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    have hexp_le : Real.exp (-(c_split * geom.g)) ≤ Real.exp (-(c_split / 2 * geom.g)) := by
      apply Real.exp_le_exp.mpr
      have hg0 : 0 ≤ geom.g := by linarith [geom.hg]
      nlinarith
    rw [hfactor, s8_hsNorm_unitary_left hUfull_star_mul]
    calc hsNorm (psdSqrt γ_exact * (P_corr - P_L) + (psdSqrt γ_exact - psdSqrt γ') * P_L)
        ≤ hsNorm (psdSqrt γ_exact * (P_corr - P_L)) +
          hsNorm ((psdSqrt γ_exact - psdSqrt γ') * P_L) := s8_hsNorm_triangle _ _
      _ ≤ hsNorm (psdSqrt γ_exact) * opNorm (P_corr - P_L) +
          hsNorm (psdSqrt γ_exact - psdSqrt γ') := by
          rw [s8_hsNorm_unitary_right hPL_mul_star]
          exact add_le_add (s8_hsNorm_mul_opNorm_right _ _) le_rfl
      _ ≤ 1 * (C_split * Real.exp (-(c_split / 2 * geom.g))) +
          Real.sqrt (2 * C_split) * Real.exp (-(c_split / 2 * geom.g)) := by
          rw [hhs_γ_exact]
          refine add_le_add (mul_le_mul_of_nonneg_left
            (hP_diff_bd.trans (mul_le_mul_of_nonneg_left hexp_le hC_split.le)) zero_le_one)
            hsqrt_diff
      _ = (C_split + Real.sqrt (2 * C_split)) * Real.exp (-(c_split / 2 * geom.g)) := by ring
  -- 6. Apply thm_4_1_doubled_gibbs and conjugate by product unitary Uplus_i ⊗ P_iᵀ
  obtain ⟨σ_gibbs, hσ_gibbs_mem, hσ_gibbs_bd⟩ :=
    hDoubGibbs H geom hHr hHs hHd hGeom V_i hVi
  let Uplus_i : ∀ i : Fin p, Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ :=
    fun i => s8_embedKtoUplus geom i (U_i i)
  let W_i : ∀ i : Fin p, Matrix (Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                                (Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ :=
    fun i => Uplus_i i ⊗ₖ (P_i i)ᵀ
  let W_prod := kronPi W_i
  have hWi_unit1 : ∀ i, (W_i i)ᴴ * W_i i = 1 := fun i => by
    dsimp only [W_i, Uplus_i]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, s8_embedKtoUplus_conjTranspose,
      ← s8_embedKtoUplus_mul, hUi_star_mul i, s8_embedKtoUplus_one]
    have hPiT : ((P_i i)ᵀ)ᴴ * (P_i i)ᵀ = 1 := by
      have hPi_r : P_i i * (P_i i)ᴴ = 1 :=
        s8_unitary_mul_conjTranspose_of_conjTranspose_mul (hPi_unit i)
      have h1 : (P_i i * (P_i i)ᴴ)ᵀ = (1 : Matrix _ _ ℂ)ᵀ := congrArg Matrix.transpose hPi_r
      rw [transpose_mul, transpose_one] at h1
      have hct : ((P_i i)ᵀ)ᴴ = ((P_i i)ᴴ)ᵀ := by
        ext a b; simp [conjTranspose_apply, transpose_apply]
      rwa [hct]
    rw [hPiT, one_kronecker_one]
  have hWprod_unit1 : W_prodᴴ * W_prod = 1 := by
    dsimp only [W_prod]
    rw [kronPi_conjTranspose, kronPi_mul]
    have : (fun i => (W_i i)ᴴ * W_i i) = fun _ => 1 := funext hWi_unit1
    rw [this, kronPi_one]
  have hWprod_unit2 : W_prod * W_prodᴴ = 1 :=
    s8_unitary_mul_conjTranspose_of_conjTranspose_mul hWprod_unit1
  let σ : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                 (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ :=
    W_prod * σ_gibbs * W_prodᴴ
  have hσ_mem : σ ∈ SepStateP (fun i => Config (geom.Uplus i) d × Config (geom.Uplus i) d) := by
    refine ⟨sepConeP_conj_kronPi W_i hσ_gibbs_mem.1, ?_⟩
    dsimp only [σ]
    rw [trace_mul_cycle, hWprod_unit1, Matrix.one_mul, hσ_gibbs_mem.2]
  have hΨ₂_doub : doubledArmMarginalPlus geom Ψ₂ =
      W_prod * doubledArmMarginalPlus geom (psdSqrt γ') * W_prodᴴ := by
    have hUfull_eq : U_full = armEmbedPlus geom (kronPi Uplus_i) :=
      s8_armEmbedK_kronPi_eq_armEmbedPlus geom U_i
    dsimp only [Ψ₂, W_prod, W_i, P_L]
    rw [hUfull_eq]
    exact s8_doubledArmMarginalPlus_mul geom (psdSqrt γ') Uplus_i P_i
  refine ⟨σ, hσ_mem, ?_⟩
  have hg0 : 0 ≤ geom.g := by linarith [geom.hg]
  have hexp1 : Real.exp (-(c_split / 2 * geom.g)) ≤ Real.exp (-(c_2 * geom.g)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left (c_split / 2) c_sep])
  have hexp2 : Real.exp (-(c_sep * geom.g)) ≤ Real.exp (-(c_2 * geom.g)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right (c_split / 2) c_sep])
  calc traceNorm (doubledArmMarginalPlus geom (G * Ω) - σ)
      ≤ traceNorm (doubledArmMarginalPlus geom (G * Ω) - doubledArmMarginalPlus geom Ψ₂) +
        traceNorm (doubledArmMarginalPlus geom Ψ₂ - σ) :=
        s8_traceNorm_sub_le _ _ _
    _ ≤ traceNorm (ketMatState (G * Ω) - ketMatState Ψ₂) +
        traceNorm (W_prod * (doubledArmMarginalPlus geom (psdSqrt γ') - σ_gibbs) * W_prodᴴ) := by
        refine add_le_add (s8_doubledArmMarginalPlus_sub_traceNorm_le geom (G * Ω) Ψ₂) ?_
        rw [hΨ₂_doub]
        dsimp only [σ]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ ≤ 2 * hsNorm (G * Ω - Ψ₂) +
        traceNorm (doubledArmMarginalPlus geom (psdSqrt γ') - σ_gibbs) := by
        refine add_le_add ?_ ?_
        · have h1 := s8_traceNorm_ketMatState_sub_le (G * Ω) Ψ₂
          rw [hGΩ_norm, hhs_Ψ₂] at h1
          linarith
        · have h1 := traceNorm_conj_unitary W_prodᴴ
            (doubledArmMarginalPlus geom (psdSqrt γ') - σ_gibbs)
            (by simpa using hWprod_unit2) (by simpa using hWprod_unit1)
          simpa using h1.le
    _ ≤ 2 * ((C_split + Real.sqrt (2 * C_split)) * Real.exp (-(c_2 * geom.g))) +
        C_sep * Real.exp (-(c_2 * geom.g)) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left
            (hhs_diff.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))) zero_le_two)
          (hσ_gibbs_bd.trans (mul_le_mul_of_nonneg_left hexp2 hC_sep.le))
    _ = C_doub * Real.exp (-(c_2 * geom.g)) := by dsimp only [C_doub]; ring

end ProductFilterDoubledSep

section TheoremD

lemma s8_ud_finset_sum {n ι : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (s : Finset ι) (f : ι → n → ℝ) :
    (∑ k ∈ s, s8_ud U (f k)) = s8_ud U (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold s8_ud
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, s8_ud_add]
    congr 1; funext x; rw [Finset.sum_insert ha]

lemma s8_opNorm_ud_le {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (a : n → ℝ) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ x, |a x| ≤ B) :
    opNorm (s8_ud U a) ≤ B := by
  rw [s8_opNorm_le_iff_psd _ hB, s8_ud_conjTranspose, s8_ud_mul hU2, ← s8_ud_const hU1 (B ^ 2),
    sub_eq_add_neg, s8_ud_neg, s8_ud_add]
  exact s8_ud_psd U fun x => by
    have h := abs_le.mp (ha x)
    nlinarith

lemma s8_kronPi_ud {p : ℕ} {α : Fin p → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (U : ∀ i : Fin p, Matrix (α i) (α i) ℂ) (a : ∀ i : Fin p, α i → ℝ) :
    kronPi (fun i => s8_ud (U i) (a i)) =
      s8_ud (kronPi U) (fun z => ∏ i : Fin p, a i (z i)) := by
  unfold s8_ud
  have hdiag : (diagonal fun z : ∀ i : Fin p, α i => ((∏ i : Fin p, a i (z i) : ℝ) : ℂ)) =
      kronPi (fun i => diagonal (fun x => ((a i x : ℝ) : ℂ))) := by
    ext x y
    simp only [kronPi, diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [Complex.ofReal_prod]
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  rw [hdiag, kronPi_conjTranspose, kronPi_mul, kronPi_mul]

lemma s8_singleArmKron_ud {p : ℕ} {α : Fin p → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (U : ∀ k : Fin p, Matrix (α k) (α k) ℂ) (hU1 : ∀ k, U k * (U k)ᴴ = 1)
    (i : Fin p) (a : α i → ℝ) :
    s8_singleArmKron α i (s8_ud (U i) a) =
      s8_ud (kronPi U) (fun z => a (z i)) := by
  have heq : s8_singleArmKron α i (s8_ud (U i) a) =
      kronPi (fun k => s8_ud (U k) (if h : k = i then fun x => a (h ▸ x) else fun _ => 1)) := by
    unfold s8_singleArmKron
    congr 1; funext k
    by_cases h : k = i
    · subst h; simp
    · simp only [dif_neg h, s8_ud_const (hU1 k) 1, Complex.ofReal_one, one_smul]
  rw [heq, s8_kronPi_ud]
  congr 1; funext z
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceDIte]
  have hrest : ∏ k ∈ Finset.univ.erase i,
      (if h : k = i then fun x => a (h ▸ x) else fun _ => (1 : ℝ)) (z k) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    rw [dif_neg (Finset.ne_of_mem_erase hk)]
  rw [hrest, mul_one]

lemma s8_convex_logZ_le {f f' f'' : ℝ → ℝ} {M₂ : ℝ} (_hM₂ : 0 ≤ M₂)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf_d : ∀ τ, HasDerivAt f (f' τ) τ) (hf'_d : ∀ τ, HasDerivAt f' (f'' τ) τ)
    (hfloor : ∀ τ, 0 ≤ τ → τ ≤ 1 → M₂ ≤ f'' τ) :
    ∀ t, 0 ≤ t → t ≤ 1 → f t ≤ -(M₂ / 2) * t * (1 - t) := by
  intro t ht0 ht1
  rcases ht0.eq_or_lt with rfl | ht0_lt
  · simp [hf0]
  rcases ht1.eq_or_lt with rfl | ht1_lt
  · simp [hf1]
  let g : ℝ → ℝ := fun τ => f τ + (M₂ / 2) * τ - (M₂ / 2) * τ ^ 2
  let g' : ℝ → ℝ := fun τ => f' τ + M₂ / 2 - M₂ * τ
  let g'' : ℝ → ℝ := fun τ => f'' τ - M₂
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_d : ∀ τ, HasDerivAt g (g' τ) τ := fun τ => by
    have h1 := (hasDerivAt_id τ).const_mul (M₂ / 2)
    have h2 := (hasDerivAt_pow 2 τ).const_mul (M₂ / 2)
    exact (((hf_d τ).add h1).sub h2).congr_deriv (by dsimp only [g']; ring)
  have hg'_d : ∀ τ, HasDerivAt g' (g'' τ) τ := fun τ =>
    (((hf'_d τ).add (hasDerivAt_const τ (M₂ / 2))).sub
      ((hasDerivAt_id τ).const_mul M₂)).congr_deriv (by dsimp only [g'']; ring)
  have hg_cont : Continuous g :=
    (show Differentiable ℝ g from fun τ => (hg_d τ).differentiableAt).continuous
  have hg'_cont : Continuous g' :=
    (show Differentiable ℝ g' from fun τ => (hg'_d τ).differentiableAt).continuous
  obtain ⟨ξ₁, ⟨hξ₁_0, hξ₁_t⟩, hslope₁⟩ :=
    exists_hasDerivAt_eq_slope g g' ht0_lt hg_cont.continuousOn (fun x _ => hg_d x)
  obtain ⟨ξ₂, ⟨hξ₂_t, hξ₂_1⟩, hslope₂⟩ :=
    exists_hasDerivAt_eq_slope g g' ht1_lt hg_cont.continuousOn (fun x _ => hg_d x)
  have hξ_lt : ξ₁ < ξ₂ := hξ₁_t.trans hξ₂_t
  obtain ⟨ζ, ⟨hζ₁, hζ₂⟩, hslope₃⟩ :=
    exists_hasDerivAt_eq_slope g' g'' hξ_lt hg'_cont.continuousOn (fun x _ => hg'_d x)
  have hg''_nonneg : 0 ≤ g'' ζ := by
    dsimp only [g'']
    linarith [hfloor ζ (by linarith) (by linarith)]
  have hg'_mono : g' ξ₁ ≤ g' ξ₂ := by
    rw [hslope₃] at hg''_nonneg
    have hden : 0 < ξ₂ - ξ₁ := sub_pos.mpr hξ_lt
    have hnum : 0 ≤ g' ξ₂ - g' ξ₁ := ((div_nonneg_iff.mp hg''_nonneg).resolve_right
      (by rintro ⟨_, h⟩; linarith)).1
    linarith
  have hgt1 : g t = t * g' ξ₁ := by
    rw [hg0, sub_zero, sub_zero] at hslope₁
    rw [hslope₁, mul_div_cancel₀ _ ht0_lt.ne']
  have hgt2 : -g t = (1 - t) * g' ξ₂ := by
    rw [hg1, zero_sub] at hslope₂
    have hne : 1 - t ≠ 0 := (sub_pos.mpr ht1_lt).ne'
    rw [hslope₂, mul_div_cancel₀ _ hne]
  have hprod_le : (1 - t) * g t ≤ t * (-g t) := by
    calc (1 - t) * g t = (1 - t) * (t * g' ξ₁) := by rw [hgt1]
      _ = t * (1 - t) * g' ξ₁ := by ring
      _ ≤ t * (1 - t) * g' ξ₂ :=
          mul_le_mul_of_nonneg_left hg'_mono (mul_nonneg ht0_lt.le (sub_pos.mpr ht1_lt).le)
      _ = t * ((1 - t) * g' ξ₂) := by ring
      _ = t * (-g t) := by rw [← hgt2]
  have hgt_le : g t ≤ 0 := by linarith
  dsimp only [g] at hgt_le
  nlinarith

lemma s8_tiltedZ_pos_and_log_le {n : Type*} [Fintype n] [DecidableEq n]
    (ρ₀ A : Matrix n n ℂ) (hρ₀_psd : ρ₀.PosSemidef) (hρ₀_tr : ρ₀.trace = 1)
    (hA : A.IsHermitian) :
    (∀ τ : ℝ, 0 < tiltedZ ρ₀ A τ) ∧
    ((ρ₀ * NormedSpace.exp A).trace = 1 →
      ∀ {M₂ : ℝ}, 0 ≤ M₂ →
        (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
          M₂ ≤ deriv (deriv (fun x => Real.log (tiltedZ ρ₀ A x))) τ) →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          tiltedZ ρ₀ A t ≤ Real.exp (-(M₂ / 2) * t * (1 - t))) := by
  obtain ⟨U, lam, hU1, hU2, hA_eq, -, -⟩ := s8_spec A hA
  let w : n → ℝ := fun i => ((Uᴴ * ρ₀ * U) i i).re
  have hw_nn : ∀ i, 0 ≤ w i := fun i =>
    (Complex.nonneg_iff.mp ((hρ₀_psd.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
  have hw_sum : ∑ i : n, w i = 1 := by
    have htr : (Uᴴ * ρ₀ * U).trace = 1 := by
      rw [trace_mul_cycle, hU1, Matrix.one_mul, hρ₀_tr]
    have hre := congrArg Complex.re htr
    simpa [trace, Complex.re_sum, w] using hre
  let Zf : ℝ → ℝ := fun τ => ∑ i : n, w i * Real.exp (τ * lam i)
  let Zf' : ℝ → ℝ := fun τ => ∑ i : n, w i * lam i * Real.exp (τ * lam i)
  let Zf'' : ℝ → ℝ := fun τ => ∑ i : n, w i * (lam i) ^ 2 * Real.exp (τ * lam i)
  have hZ_eq : ∀ τ : ℝ, tiltedZ ρ₀ A τ = Zf τ := by
    intro τ
    unfold tiltedZ
    have hexp : NormedSpace.exp (((τ : ℝ) : ℂ) • A) = s8_ud U (fun i => Real.exp (τ * lam i)) := by
      rw [hA_eq, s8_ud_smul, s8_exp_ud hU1 hU2]
    rw [hexp]
    unfold s8_ud
    have htr : (ρ₀ * (U * diagonal (fun i => ((Real.exp (τ * lam i) : ℝ) : ℂ)) * Uᴴ)).trace =
        ((Uᴴ * ρ₀ * U) * diagonal (fun i => ((Real.exp (τ * lam i) : ℝ) : ℂ))).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [htr, trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hZ_pos : ∀ τ : ℝ, 0 < tiltedZ ρ₀ A τ := by
    intro τ
    rw [hZ_eq τ]
    obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset n), 0 < w i₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : n, w i ≤ 0 := Finset.sum_nonpos hall
      linarith
    have hpos₀ : 0 < w i₀ * Real.exp (τ * lam i₀) := mul_pos hi₀ (Real.exp_pos _)
    exact hpos₀.trans_le (Finset.single_le_sum (f := fun i => w i * Real.exp (τ * lam i))
      (fun i _ => mul_nonneg (hw_nn i) (Real.exp_pos (τ * lam i)).le) (Finset.mem_univ i₀))
  refine ⟨hZ_pos, fun hZ1_tr M₂ hM₂ hfloor t ht0 ht1 => ?_⟩
  have hZf_d : ∀ τ : ℝ, HasDerivAt Zf (Zf' τ) τ := fun τ =>
    HasDerivAt.fun_sum fun i _ =>
      ((((hasDerivAt_id τ).mul_const (lam i)).exp).const_mul (w i)).congr_deriv
        (by dsimp only [id]; ring_nf)
  have hZf'_d : ∀ τ : ℝ, HasDerivAt Zf' (Zf'' τ) τ := fun τ =>
    HasDerivAt.fun_sum fun i _ =>
      ((((hasDerivAt_id τ).mul_const (lam i)).exp).const_mul (w i * lam i)).congr_deriv
        (by dsimp only [id]; ring_nf)
  let logZ : ℝ → ℝ := fun x => Real.log (tiltedZ ρ₀ A x)
  have hlogZ_eq : logZ = fun x => Real.log (Zf x) :=
    funext fun x => congrArg Real.log (hZ_eq x)
  have hlog_d1 : ∀ τ : ℝ, HasDerivAt logZ (Zf' τ / Zf τ) τ := fun τ => by
    rw [hlogZ_eq]
    exact (hZf_d τ).log (hZ_eq τ ▸ (hZ_pos τ).ne')
  have hderiv1_eq : deriv logZ = fun τ => Zf' τ / Zf τ :=
    funext fun τ => (hlog_d1 τ).deriv
  have hlog_d2 : ∀ τ : ℝ, HasDerivAt (fun x => Zf' x / Zf x)
      ((Zf'' τ * Zf τ - Zf' τ * Zf' τ) / (Zf τ) ^ 2) τ := fun τ =>
    (hZf'_d τ).div (hZf_d τ) (hZ_eq τ ▸ (hZ_pos τ).ne')
  have hderiv2_eq : ∀ τ : ℝ,
      deriv (deriv logZ) τ = (Zf'' τ * Zf τ - Zf' τ * Zf' τ) / (Zf τ) ^ 2 := fun τ => by
    rw [hderiv1_eq]; exact (hlog_d2 τ).deriv
  have hlog0 : logZ 0 = 0 := by
    dsimp only [logZ]; unfold tiltedZ
    simp [hρ₀_tr]
  have hlog1 : logZ 1 = 0 := by
    dsimp only [logZ]; unfold tiltedZ
    simp [hZ1_tr]
  have hle := s8_convex_logZ_le hM₂ hlog0 hlog1 hlog_d1 hlog_d2
    (fun τ h0 h1 => by rw [← hderiv2_eq τ]; exact hfloor τ h0 h1) t ht0 ht1
  rw [← Real.exp_log (hZ_pos t)]
  exact Real.exp_le_exp.mpr hle

lemma s8_armCanonicalField_normV_nonneg {D d p R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) : 0 ≤ A.normV :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma s8_armCanonicalField_isHermitian {D d p R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) : A.toMatrix.IsHermitian := by
  unfold ArmCanonicalField.toMatrix
  refine s8_isHermitian_finset_sum _ _ fun i _ => ?_
  rw [s8_armField_arm_eq_armEmbed A i]
  unfold Matrix.IsHermitian
  rw [s8_armEmbed_conjTranspose, s8_singleArmKron_conjTranspose,
    (s8_armFieldLoc_isHermitian A i).eq]

lemma s8_armField_arm_isHermitian {D d p R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (i : Fin p) :
    ((A.arm i).toMatrix).IsHermitian := by
  rw [s8_armField_arm_eq_armEmbed A i]
  unfold Matrix.IsHermitian
  rw [s8_armEmbed_conjTranspose, s8_singleArmKron_conjTranspose,
    (s8_armFieldLoc_isHermitian A i).eq]

lemma s8_exp_real_smul_herm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (c : ℝ) :
    (NormedSpace.exp (((c : ℝ) : ℂ) • M)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hM.eq, Complex.star_def,
    Complex.conj_ofReal]

/-- Projective reference-arm instrument trace-norm contraction on doubled `Uplus`. -/
lemma s8_proj_instrument_traceNorm_sum_le {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p)
    (eproj : ∀ i : Fin p, Config (geom.Uplus i) d →
      Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ)
    (heproj_herm : ∀ i m_i, (eproj i m_i).IsHermitian)
    (heproj_idem : ∀ i m_i, eproj i m_i * eproj i m_i = eproj i m_i)
    (heproj_sum : ∀ i, ∑ m_i : Config (geom.Uplus i) d, eproj i m_i = 1)
    {Δ : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
                (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ}
    (hΔ : Δ.IsHermitian) :
    let K : (∀ i : Fin p, Config (geom.Uplus i) d) →
        Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
               (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ :=
      fun m => kronPi fun i =>
        (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ (eproj i (m i))ᵀ
    (∑ m : ∀ i : Fin p, Config (geom.Uplus i) d,
      traceNorm (s8_traceDoubledPlusToU geom (K m * Δ * (K m)ᴴ))) ≤ traceNorm Δ := by
  intro K
  obtain ⟨P, N, hP_psd, hN_psd, hΔ_eq, hPN_tr⟩ := s8_hermitian_posNeg_decomp hΔ
  have hKm_sq : ∀ m, (K m)ᴴ * K m = K m := fun m => by
    dsimp only [K]
    rw [kronPi_conjTranspose, kronPi_mul]
    congr 1; funext i
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    congr 1
    have hct : ((eproj i (m i))ᵀ)ᴴ = ((eproj i (m i))ᴴ)ᵀ := by
      ext a b; simp [conjTranspose_apply, transpose_apply]
    rw [hct, (heproj_herm i (m i)).eq, ← transpose_mul, heproj_idem i (m i)]
  have hK_sum : ∑ m : ∀ i : Fin p, Config (geom.Uplus i) d, K m = 1 := by
    dsimp only [K]
    have hprod_sum : (∑ m : ∀ i : Fin p, Config (geom.Uplus i) d,
        kronPi fun i =>
          (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ
            (eproj i (m i))ᵀ) =
        kronPi (fun i => ∑ m_i : Config (geom.Uplus i) d,
          (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ
            (eproj i m_i)ᵀ) := by
      ext x y
      simp only [Matrix.sum_apply, kronPi]
      exact (Fintype.prod_sum fun i m_i =>
        ((1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ
          (eproj i m_i)ᵀ) (x i) (y i)).symm
    rw [hprod_sum]
    have hinner : (fun i : Fin p => ∑ m_i : Config (geom.Uplus i) d,
        (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ (eproj i m_i)ᵀ) =
        fun _ => 1 := by
      funext i
      have hkr_sum : (∑ m_i : Config (geom.Uplus i) d,
          (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ (eproj i m_i)ᵀ) =
          (1 : Matrix (Config (geom.Uplus i) d) (Config (geom.Uplus i) d) ℂ) ⊗ₖ
            (∑ m_i : Config (geom.Uplus i) d, eproj i m_i)ᵀ := by
        ext a b
        simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
      rw [hkr_sum, heproj_sum i, transpose_one, one_kronecker_one]
    rw [hinner, kronPi_one]
  have htr_sum : ∀ X : Matrix (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d)
      (∀ i : Fin p, Config (geom.Uplus i) d × Config (geom.Uplus i) d) ℂ,
      (∑ m, (s8_traceDoubledPlusToU geom (K m * X * (K m)ᴴ)).trace.re) = X.trace.re := by
    intro X
    have h1 : ∀ m, (s8_traceDoubledPlusToU geom (K m * X * (K m)ᴴ)).trace = (K m * X).trace := by
      intro m
      rw [s8_traceDoubledPlusToU_trace, trace_mul_cycle, hKm_sq m]
    simp_rw [h1, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hK_sum, Matrix.one_mul]
  calc (∑ m, traceNorm (s8_traceDoubledPlusToU geom (K m * Δ * (K m)ᴴ)))
      ≤ ∑ m, ((s8_traceDoubledPlusToU geom (K m * P * (K m)ᴴ)).trace.re +
              (s8_traceDoubledPlusToU geom (K m * N * (K m)ᴴ)).trace.re) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [hΔ_eq, Matrix.mul_sub, Matrix.sub_mul, s8_traceDoubledPlusToU_sub]
        exact s8_traceNorm_sub_posSemidef_le
          (s8_traceDoubledPlusToU_posSemidef geom (hP_psd.mul_mul_conjTranspose_same (K m)))
          (s8_traceDoubledPlusToU_posSemidef geom (hN_psd.mul_mul_conjTranspose_same (K m)))
    _ = (∑ m, (s8_traceDoubledPlusToU geom (K m * P * (K m)ᴴ)).trace.re) +
        (∑ m, (s8_traceDoubledPlusToU geom (K m * N * (K m)ᴴ)).trace.re) :=
        Finset.sum_add_distrib
    _ = P.trace.re + N.trace.re := by rw [htr_sum P, htr_sum N]
    _ = traceNorm Δ := hPN_tr


end TheoremD

end ThermalTriviality
