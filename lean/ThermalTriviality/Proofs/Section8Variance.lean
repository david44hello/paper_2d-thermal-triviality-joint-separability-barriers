-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.Section8Core

/-!
# Section 8 Variance Floor: Lemma 8.3 (Decay-Free Variance Floor)

Proves the exact second-derivative identity `(log Z)''(t) = Var_{γ_t}(A)` and the uniform
decay-free variance floor `Var_{γ_t}(A) ≥ c₀ v` for `0 ≤ t ≤ 1`, uniformly over all finite
lattices `Λ ⊆ ℤ^D`, local Hamiltonians `H`, admissible geometries `geom`, arm canonical fields `A`,
and bounded line-evolution products `F`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

private lemma ite_true {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_false {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

section Lemma83

open scoped Matrix.Norms.L2Operator

private lemma exp_real_smul_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (τ : ℝ) :
    NormedSpace.exp (((τ : ℝ) : ℂ) • A) =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((Real.exp (τ * hA.eigenvalues i) : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  let uU : (Matrix n n ℂ)ˣ :=
    ⟨U, Uᴴ, Unitary.coe_mul_star_self hA.eigenvectorUnitary,
      Unitary.coe_star_mul_self hA.eigenvectorUnitary⟩
  have hA_eq : ((τ : ℝ) : ℂ) • A =
      (↑uU : Matrix n n ℂ) *
        diagonal (fun i => ((τ * hA.eigenvalues i : ℝ) : ℂ)) *
        (↑(uU⁻¹) : Matrix n n ℂ) := by
    have hspec := hA.spectral_theorem
    conv_lhs => rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, uU, U, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal, star_eq_conjTranspose]
    change ((τ : ℝ) : ℂ) • ((hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ) = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_mul]
    · simp [hij]
  rw [hA_eq, Matrix.exp_units_conj uU, Matrix.exp_diagonal]
  congr 1; congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  · simp [hij]

private lemma exp_real_smul_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (τ : ℝ) :
    (NormedSpace.exp (((τ : ℝ) : ℂ) • A)).IsHermitian := by
  rw [exp_real_smul_spectral hA τ]
  change ((hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((Real.exp (τ * hA.eigenvalues i) : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ)ᴴ = _
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  congr 1; congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  · simp [hij]

private lemma trace_mul_spectral_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (ρ₀ : Matrix n n ℂ) (_hρ₀ : ρ₀.IsHermitian)
    (g : n → ℝ) :
    (ρ₀ * ((hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => (g i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ)).trace.re =
      ∑ i : n, (((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * ρ₀ *
        (hA.eigenvectorUnitary : Matrix n n ℂ)) i i).re * g i := by
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have htr : (ρ₀ * (U * diagonal (fun i => (g i : ℂ)) * Uᴴ)).trace =
      ((Uᴴ * ρ₀ * U) * diagonal (fun i => (g i : ℂ))).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [htr, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag_apply, mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, U]

/-- Lemma 8.3 (`lem:D-var`), part 1 (exact second derivative identity):
for Hermitian `A` and positive semidefinite `ρ₀ = F Ω Ω† F†` with `Z(t) = Tr(ρ₀ e^{t A}) > 0`,
`(log Z)''(t) = Var_{γ_t}(A)`. -/
theorem lem_8_3_second_deriv {n : Type*} [Fintype n] [DecidableEq n]
    (ρ₀ A F Ω : Matrix n n ℂ) (hA : A.IsHermitian) (hρ₀ : ρ₀ = F * (Ω * Ωᴴ) * Fᴴ)
    (t : ℝ) (hZ : 0 < tiltedZ ρ₀ A t) :
    deriv (deriv (fun τ => Real.log (tiltedZ ρ₀ A τ))) t =
      stateVar (tiltedGamma ρ₀ A F Ω t) A := by
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hρ₀_herm : ρ₀.IsHermitian := by
    rw [hρ₀]
    change (F * (Ω * Ωᴴ) * Fᴴ)ᴴ = F * (Ω * Ωᴴ) * Fᴴ
    simp [conjTranspose_mul, Matrix.mul_assoc]
  let w : n → ℝ := fun i => ((Uᴴ * ρ₀ * U) i i).re
  let lam : n → ℝ := hA.eigenvalues
  let Zf : ℝ → ℝ := fun τ => ∑ i : n, w i * Real.exp (τ * lam i)
  let Zf' : ℝ → ℝ := fun τ => ∑ i : n, w i * lam i * Real.exp (τ * lam i)
  let Zf'' : ℝ → ℝ := fun τ => ∑ i : n, w i * (lam i) ^ 2 * Real.exp (τ * lam i)
  have hZ_eq : ∀ τ : ℝ, tiltedZ ρ₀ A τ = Zf τ := by
    intro τ
    unfold tiltedZ
    rw [exp_real_smul_spectral hA τ, trace_mul_spectral_diag hA ρ₀ hρ₀_herm]
  have hZf_deriv : ∀ τ : ℝ, HasDerivAt Zf (Zf' τ) τ := by
    intro τ
    have hterm : ∀ i : n, HasDerivAt (fun x : ℝ => w i * Real.exp (x * lam i))
        (w i * lam i * Real.exp (τ * lam i)) τ := by
      intro i
      have h1 : HasDerivAt (fun x : ℝ => x * lam i) (lam i) τ := by
        simpa using (hasDerivAt_id τ).mul_const (lam i)
      have h2 := h1.exp
      have h3 := h2.const_mul (w i)
      convert h3 using 1
      ring
    exact HasDerivAt.fun_sum fun i _ => hterm i
  have hZf'_deriv : ∀ τ : ℝ, HasDerivAt Zf' (Zf'' τ) τ := by
    intro τ
    have hterm : ∀ i : n, HasDerivAt (fun x : ℝ => w i * lam i * Real.exp (x * lam i))
        (w i * (lam i) ^ 2 * Real.exp (τ * lam i)) τ := by
      intro i
      have h1 : HasDerivAt (fun x : ℝ => x * lam i) (lam i) τ := by
        simpa using (hasDerivAt_id τ).mul_const (lam i)
      have h2 := h1.exp
      have h3 := h2.const_mul (w i * lam i)
      convert h3 using 1
      ring
    exact HasDerivAt.fun_sum fun i _ => hterm i
  have hZt_pos : 0 < Zf t := by linarith [hZ_eq t]
  have hZf_cont : Continuous Zf := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  have hEv_pos : ∀ᶠ τ in nhds t, 0 < Zf τ :=
    (hZf_cont.tendsto t).eventually (Ioi_mem_nhds hZt_pos)
  have hderiv1 : ∀ᶠ τ in nhds t, deriv (fun x => Real.log (Zf x)) τ = Zf' τ / Zf τ := by
    filter_upwards [hEv_pos] with τ hτ
    exact ((hZf_deriv τ).log hτ.ne').deriv
  have hderiv2_ratio : HasDerivAt (fun τ => Zf' τ / Zf τ)
      ((Zf'' t * Zf t - Zf' t * Zf' t) / (Zf t) ^ 2) t :=
    (hZf'_deriv t).div (hZf_deriv t) hZt_pos.ne'
  have hderiv2 : deriv (deriv (fun τ => Real.log (tiltedZ ρ₀ A τ))) t =
      Zf'' t / Zf t - (Zf' t / Zf t) ^ 2 := by
    have hfun : (fun τ => Real.log (tiltedZ ρ₀ A τ)) = (fun τ => Real.log (Zf τ)) :=
      funext fun τ => congrArg Real.log (hZ_eq τ)
    rw [hfun]
    have heq_deriv : deriv (deriv (fun τ => Real.log (Zf τ))) t =
        deriv (fun τ => Zf' τ / Zf τ) t :=
      Filter.EventuallyEq.deriv_eq hderiv1
    rw [heq_deriv, hderiv2_ratio.deriv]
    have hne : Zf t ≠ 0 := hZt_pos.ne'
    field_simp
  rw [hderiv2]
  have hγ_eq : tiltedGamma ρ₀ A F Ω t =
      (((tiltedZ ρ₀ A t)⁻¹ : ℝ) : ℂ) •
        (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * ρ₀ *
          NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A))) := by
    unfold tiltedGamma tiltedPsi tiltedJ
    have hE_herm : (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)))ᴴ =
        NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) :=
      (exp_real_smul_isHermitian hA (t / 2)).eq
    simp only [conjTranspose_smul, conjTranspose_mul, hE_herm, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← mul_inv, Real.mul_self_sqrt hZ.le, hρ₀]
    simp [Matrix.mul_assoc]
  have hE_sq : NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) *
      NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) =
      NormedSpace.exp (((t : ℝ) : ℂ) • A) := by
    have hcomm : Commute ((((t / 2 : ℝ) : ℂ) • A)) ((((t / 2 : ℝ) : ℂ) • A)) := Commute.refl _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    congr 1
    rw [← Complex.ofReal_add, add_halves]
  have hA_spec : A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, U, lam, Function.comp_def, star_eq_conjTranspose]
  have hcommA : Commute (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A))) A := by
    unfold Commute SemiconjBy
    rw [exp_real_smul_spectral hA (t / 2)]
    conv_lhs => arg 2; rw [hA_spec]
    conv_rhs => arg 1; rw [hA_spec]
    simp only [Matrix.mul_assoc, U, lam]
    rw [← Matrix.mul_assoc (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ, hUstarU, Matrix.one_mul,
      ← Matrix.mul_assoc (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ, hUstarU, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    congr 1; congr 1
    ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
  have hExpA_mul_A : NormedSpace.exp (((t : ℝ) : ℂ) • A) * A =
      U * diagonal (fun i => ((lam i * Real.exp (t * lam i) : ℝ) : ℂ)) * Uᴴ := by
    rw [exp_real_smul_spectral hA t]
    conv_lhs => arg 2; rw [hA_spec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUstarU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, lam, Complex.ofReal_mul]; ring
    · simp [hij]
  have hExpA_mul_AA : NormedSpace.exp (((t : ℝ) : ℂ) • A) * (A * A) =
      U * diagonal (fun i => (((lam i) ^ 2 * Real.exp (t * lam i) : ℝ) : ℂ)) * Uᴴ := by
    rw [← Matrix.mul_assoc, hExpA_mul_A]
    conv_lhs => arg 2; rw [hA_spec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUstarU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, Complex.ofReal_mul, Complex.ofReal_pow]; ring
    · simp [hij]
  have htr_A : (tiltedGamma ρ₀ A F Ω t * A).trace.re = Zf' t / Zf t := by
    rw [hγ_eq, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hcyc : (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * ρ₀ *
        NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * A).trace =
        (ρ₀ * (NormedSpace.exp (((t : ℝ) : ℂ) • A) * A)).trace := by
      calc (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * ρ₀ *
              NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * A).trace
          = (ρ₀ * (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) *
              (A * NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A))))).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = (ρ₀ * (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) *
              (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * A))).trace := by
            rw [← hcommA.eq]
        _ = (ρ₀ * (NormedSpace.exp (((t : ℝ) : ℂ) • A) * A)).trace := by
            rw [← Matrix.mul_assoc (NormedSpace.exp _), hE_sq]
    rw [hcyc, hExpA_mul_A, trace_mul_spectral_diag hA ρ₀ hρ₀_herm]
    rw [hZ_eq t, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have htr_AA : (tiltedGamma ρ₀ A F Ω t * (A * A)).trace.re = Zf'' t / Zf t := by
    rw [hγ_eq, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hcyc : (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * ρ₀ *
        NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * (A * A)).trace =
        (ρ₀ * (NormedSpace.exp (((t : ℝ) : ℂ) • A) * (A * A))).trace := by
      have hcommAA : Commute (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A))) (A * A) :=
        hcommA.mul_right hcommA
      calc (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * ρ₀ *
              NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * (A * A)).trace
          = (ρ₀ * (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) *
              ((A * A) * NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A))))).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = (ρ₀ * (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) *
              (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * (A * A)))).trace := by
            rw [← hcommAA.eq]
        _ = (ρ₀ * (NormedSpace.exp (((t : ℝ) : ℂ) • A) * (A * A))).trace := by
            rw [← Matrix.mul_assoc (NormedSpace.exp _), hE_sq]
    rw [hcyc, hExpA_mul_AA, trace_mul_spectral_diag hA ρ₀ hρ₀_herm]
    rw [hZ_eq t, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  unfold stateVar
  rw [htr_A, htr_AA]

/-! ### Block 1: Finite Weyl–Heisenberg unitary 1-design -/

private def weylShift {N : ℕ} (_hN : 0 < N) (s : Fin N) : Fin N ≃ Fin N where
  toFun a :=
    if h : a.val + s.val < N then ⟨a.val + s.val, h⟩
    else ⟨a.val + s.val - N, by omega⟩
  invFun b :=
    if _h : s.val ≤ b.val then ⟨b.val - s.val, by omega⟩
    else ⟨b.val + N - s.val, by omega⟩
  left_inv a := by
    have ha := a.isLt; have hs := s.isLt
    by_cases h : a.val + s.val < N
    · simp only [dite_eq_left h]
      have hle : s.val ≤ a.val + s.val := Nat.le_add_left _ _
      simp only [dite_eq_left hle]
      ext; dsimp only; omega
    · simp only [dite_eq_right h]
      have hnot : ¬ s.val ≤ a.val + s.val - N := by omega
      simp only [dite_eq_right hnot]
      ext; dsimp only; omega
  right_inv b := by
    have hb := b.isLt; have hs := s.isLt
    by_cases h : s.val ≤ b.val
    · simp only [dite_eq_left h]
      have hlt : b.val - s.val + s.val < N := by omega
      simp only [dite_eq_left hlt]
      ext; dsimp only; omega
    · simp only [dite_eq_right h]
      have hnot : ¬ (b.val + N - s.val) + s.val < N := by omega
      simp only [dite_eq_right hnot]
      ext; dsimp only; omega

private lemma weylShift_comm {N : ℕ} (hN : 0 < N) (s b : Fin N) :
    weylShift hN s b = weylShift hN b s := by
  change (weylShift hN s).toFun b = (weylShift hN b).toFun s
  dsimp only [weylShift]
  have hs := s.isLt; have hb := b.isLt
  split_ifs <;> (ext; dsimp only; omega)

private noncomputable def unitPhase (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private lemma unitPhase_zero : unitPhase 0 = 1 := by
  unfold unitPhase; simp

private lemma unitPhase_add (θ₁ θ₂ : ℝ) :
    unitPhase θ₁ * unitPhase θ₂ = unitPhase (θ₁ + θ₂) := by
  unfold unitPhase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma star_unitPhase (θ : ℝ) : star (unitPhase θ) = unitPhase (-θ) := by
  apply Complex.ext
  · simp [unitPhase, Complex.exp_re]
  · simp [unitPhase, Complex.exp_im]

private lemma star_unitPhase_mul_self (θ : ℝ) :
    star (unitPhase θ) * unitPhase θ = 1 := by
  rw [star_unitPhase, unitPhase_add, neg_add_cancel, unitPhase_zero]

private lemma unitPhase_mul_star_self (θ : ℝ) :
    unitPhase θ * star (unitPhase θ) = 1 := by
  rw [mul_comm, star_unitPhase_mul_self]

private lemma unitPhase_nat_mul (r : ℕ) (θ : ℝ) :
    unitPhase ((r : ℝ) * θ) = (unitPhase θ) ^ r := by
  unfold unitPhase
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma weyl_phase_sum {N : ℕ} (hN : 0 < N) {k : ℤ}
    (hlo : -(N : ℤ) < k) (hhi : k < (N : ℤ)) :
    ∑ r : Fin N, (unitPhase (((k : ℝ) / (N : ℝ)) * (2 * Real.pi))) ^ r.val =
      if k = 0 then (N : ℂ) else 0 := by
  let ω : ℂ := unitPhase (((k : ℝ) / (N : ℝ)) * (2 * Real.pi))
  change ∑ r : Fin N, ω ^ r.val = _
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_true rfl]
    have hω1 : ω = 1 := by dsimp only [ω]; simp [unitPhase_zero]
    simp [hω1]
  · rw [ite_false hk0]
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hωN : ω ^ N = 1 := by
      dsimp only [ω, unitPhase]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (((((k : ℝ) / (N : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          ((k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hω_ne1 : ω ≠ 1 := by
      let θ : ℝ := ((k : ℝ) / (N : ℝ)) * (2 * Real.pi)
      have hω_re : ω.re = Real.cos θ := by
        dsimp only [ω, unitPhase, θ]
        simp [Complex.exp_re]
      have hkR_lo : -(N : ℝ) < (k : ℝ) := by exact_mod_cast hlo
      have hkR_hi : (k : ℝ) < (N : ℝ) := by exact_mod_cast hhi
      have hkR_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
      have hdiv_lo : (-1 : ℝ) < (k : ℝ) / (N : ℝ) := by
        rw [lt_div_iff₀ hN_posR]; linarith
      have hdiv_hi : (k : ℝ) / (N : ℝ) < 1 := by
        rw [div_lt_iff₀ hN_posR]; linarith
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      have hθ_lo : -(2 * Real.pi) < θ := by dsimp only [θ]; nlinarith
      have hθ_hi : θ < 2 * Real.pi := by dsimp only [θ]; nlinarith
      have hθ_ne : θ ≠ 0 := mul_ne_zero (div_ne_zero hkR_ne hN_posR.ne') h2pi.ne'
      have hcos_ne : Real.cos θ ≠ 1 := fun hc =>
        hθ_ne ((Real.cos_eq_one_iff_of_lt_of_lt hθ_lo hθ_hi).mp hc)
      intro h1
      apply hcos_ne
      rw [← hω_re, h1, Complex.one_re]
    rw [Fin.sum_univ_eq_sum_range (fun r => ω ^ r) N]
    have hgeom := geom_sum_mul ω N
    rw [hωN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne1)

private noncomputable def weylUnitary {N : ℕ} (hN : 0 < N) (p : Fin N × Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b =>
    if a = weylShift hN p.2 b then
      unitPhase ((((p.1.val : ℝ) * (a.val : ℝ)) / (N : ℝ)) * (2 * Real.pi))
    else 0

private lemma weylUnitary_conjTranspose_mul_self {N : ℕ} (hN : 0 < N) (p : Fin N × Fin N) :
    (weylUnitary hN p)ᴴ * (weylUnitary hN p) = 1 := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, conjTranspose_apply, weylUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single (weylShift hN p.2 b₁)]
  · rw [ite_true rfl]
    by_cases hb : b₁ = b₂
    · subst hb
      rw [ite_true rfl, star_unitPhase_mul_self, one_apply_eq]
    · have hne : weylShift hN p.2 b₁ ≠ weylShift hN p.2 b₂ :=
        fun h => hb ((weylShift hN p.2).injective h)
      rw [ite_false hne, mul_zero, one_apply_ne hb]
  · intro a _ ha
    rw [ite_false ha, star_zero, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma weylUnitary_mul_conjTranspose_self {N : ℕ} (hN : 0 < N) (p : Fin N × Fin N) :
    (weylUnitary hN p) * (weylUnitary hN p)ᴴ = 1 := by
  ext a₁ a₂
  simp only [Matrix.mul_apply, conjTranspose_apply, weylUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single ((weylShift hN p.2).symm a₁)]
  · have h1 : a₁ = weylShift hN p.2 ((weylShift hN p.2).symm a₁) := by simp
    rw [ite_true h1]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [ite_true h1, unitPhase_mul_star_self, one_apply_eq]
    · have hne : a₂ ≠ weylShift hN p.2 ((weylShift hN p.2).symm a₁) := by
        rw [← h1]; exact Ne.symm ha
      rw [ite_false hne, star_zero, mul_zero, one_apply_ne ha]
  · intro b _ hb
    have hne : a₁ ≠ weylShift hN p.2 b := fun h =>
      hb (by rw [h, Equiv.symm_apply_apply])
    rw [ite_false hne, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma opNorm_weylUnitary_le_one {N : ℕ} (hN : 0 < N) (p : Fin N × Fin N) :
    opNorm (weylUnitary hN p) ≤ 1 :=
  opNorm_le_one_of_conjTranspose_mul_self (weylUnitary_conjTranspose_mul_self hN p)

private lemma weylUnitary_conj_apply {N : ℕ} (hN : 0 < N)
    (M : Matrix (Fin N) (Fin N) ℂ) (r s b₁ b₂ : Fin N) :
    ((weylUnitary hN (r, s))ᴴ * M * (weylUnitary hN (r, s))) b₁ b₂ =
      M (weylShift hN s b₁) (weylShift hN s b₂) *
        (unitPhase (((((weylShift hN s b₂).val : ℤ) - ((weylShift hN s b₁).val : ℤ) : ℤ) : ℝ) /
          (N : ℝ) * (2 * Real.pi))) ^ r.val := by
  let a₁ := weylShift hN s b₁
  let a₂ := weylShift hN s b₂
  simp only [Matrix.mul_apply, conjTranspose_apply, weylUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single a₂]
  · rw [ite_true rfl, Finset.sum_eq_single a₁]
    · rw [ite_true rfl]
      have hph : star (unitPhase ((((r.val : ℝ) * (a₁.val : ℝ)) / (N : ℝ)) * (2 * Real.pi))) *
          unitPhase ((((r.val : ℝ) * (a₂.val : ℝ)) / (N : ℝ)) * (2 * Real.pi)) =
          (unitPhase (((((a₂.val : ℤ) - (a₁.val : ℤ) : ℤ) : ℝ) / (N : ℝ)) * (2 * Real.pi))) ^ r.val := by
        rw [star_unitPhase, unitPhase_add, ← unitPhase_nat_mul]
        congr 1
        push_cast
        ring
      calc star (unitPhase ((((r.val : ℝ) * (a₁.val : ℝ)) / (N : ℝ)) * (2 * Real.pi))) *
            M a₁ a₂ *
            unitPhase ((((r.val : ℝ) * (a₂.val : ℝ)) / (N : ℝ)) * (2 * Real.pi))
          = M a₁ a₂ *
            (star (unitPhase ((((r.val : ℝ) * (a₁.val : ℝ)) / (N : ℝ)) * (2 * Real.pi))) *
              unitPhase ((((r.val : ℝ) * (a₂.val : ℝ)) / (N : ℝ)) * (2 * Real.pi))) := by ring
        _ = _ := by rw [hph]
    · intro x _ hx
      rw [ite_false hx, star_zero, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro y _ hy
    rw [ite_false hy, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private theorem weylUnitary_twirl {N : ℕ} (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ p : Fin N × Fin N, (weylUnitary hN p)ᴴ * M * (weylUnitary hN p) =
      ((N : ℂ) * M.trace) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext b₁ b₂
  rw [Matrix.sum_apply, Fintype.sum_prod_type_right]
  simp_rw [weylUnitary_conj_apply hN M]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [sub_self, Int.cast_zero, zero_div, zero_mul, unitPhase_zero, one_pow, mul_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    have hr : ∀ s : Fin N, (∑ _r : Fin N, M (weylShift hN s b₁) (weylShift hN s b₁)) =
        (N : ℂ) * M (weylShift hN b₁ s) (weylShift hN b₁ s) := by
      intro s
      rw [weylShift_comm hN s b₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hr, ← Finset.mul_sum]
    have htr : ∑ s : Fin N, M (weylShift hN b₁ s) (weylShift hN b₁ s) = M.trace :=
      Equiv.sum_comp (weylShift hN b₁) (fun a => M a a)
    rw [htr]
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hb, smul_eq_mul, mul_zero]
    apply Finset.sum_eq_zero
    intro s _
    rw [← Finset.mul_sum]
    let k : ℤ := ((weylShift hN s b₂).val : ℤ) - ((weylShift hN s b₁).val : ℤ)
    have hk_ne : k ≠ 0 := by
      intro hk0
      have heq_val : (weylShift hN s b₂).val = (weylShift hN s b₁).val := by omega
      exact hb ((weylShift hN s).injective (Fin.ext heq_val)).symm
    have hk_lo : -(N : ℤ) < k := by
      have h1 := (weylShift hN s b₁).isLt
      omega
    have hk_hi : k < (N : ℤ) := by
      have h2 := (weylShift hN s b₂).isLt
      omega
    have hsum := weyl_phase_sum hN hk_lo hk_hi
    change M (weylShift hN s b₁) (weylShift hN s b₂) *
      ∑ r : Fin N, (unitPhase (((k : ℝ) / (N : ℝ)) * (2 * Real.pi))) ^ r.val = 0
    rw [hsum, ite_false hk_ne, mul_zero]

private noncomputable def weylBasis (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (p : Fin (Fintype.card α) × Fin (Fintype.card α)) : Matrix α α ℂ :=
  let e := Fintype.equivFin α
  Matrix.of fun x y => weylUnitary Fintype.card_pos p (e x) (e y)

private lemma weylBasis_conjTranspose_mul_self (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (p : Fin (Fintype.card α) × Fin (Fintype.card α)) :
    (weylBasis α p)ᴴ * (weylBasis α p) = 1 := by
  let e := Fintype.equivFin α
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, weylBasis, Matrix.of_apply]
  have hsum := Equiv.sum_comp e (fun i =>
    star (weylUnitary Fintype.card_pos p i (e x)) * weylUnitary Fintype.card_pos p i (e y))
  change (∑ z : α, star (weylUnitary Fintype.card_pos p (e z) (e x)) *
    weylUnitary Fintype.card_pos p (e z) (e y)) = (1 : Matrix α α ℂ) x y
  rw [hsum]
  have hu := congrFun (congrFun (weylUnitary_conjTranspose_mul_self Fintype.card_pos p) (e x)) (e y)
  simp only [Matrix.mul_apply, conjTranspose_apply] at hu
  rw [hu]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hexy : e x ≠ e y := fun h => hxy (e.injective h)
    rw [one_apply_ne hexy, one_apply_ne hxy]

private lemma opNorm_weylBasis_le_one (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (p : Fin (Fintype.card α) × Fin (Fintype.card α)) :
    opNorm (weylBasis α p) ≤ 1 :=
  opNorm_le_one_of_conjTranspose_mul_self (weylBasis_conjTranspose_mul_self α p)

private lemma weylBasis_twirl (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (M : Matrix α α ℂ) :
    ∑ p : Fin (Fintype.card α) × Fin (Fintype.card α),
      (weylBasis α p)ᴴ * M * (weylBasis α p) =
      (((Fintype.card α : ℂ) * M.trace)) • (1 : Matrix α α ℂ) := by
  let e := Fintype.equivFin α
  let M' : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ :=
    Matrix.of fun i j => M (e.symm i) (e.symm j)
  have htr : M'.trace = M.trace := by
    simp only [Matrix.trace, diag_apply, M', Matrix.of_apply]
    exact Equiv.sum_comp e.symm (fun x => M x x)
  have hentry : ∀ (p : Fin (Fintype.card α) × Fin (Fintype.card α)) (x y : α),
      ((weylBasis α p)ᴴ * M * (weylBasis α p)) x y =
        ((weylUnitary Fintype.card_pos p)ᴴ * M' * (weylUnitary Fintype.card_pos p)) (e x) (e y) := by
    intro p x y
    simp only [Matrix.mul_apply, conjTranspose_apply, weylBasis, M', Matrix.of_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e]
    · simp [e]
  ext x y
  rw [Matrix.sum_apply]
  simp_rw [hentry]
  have htw := congrFun (congrFun (weylUnitary_twirl Fintype.card_pos M') (e x)) (e y)
  rw [Matrix.sum_apply] at htw
  rw [htw, htr]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hexy : e x ≠ e y := fun h => hxy (e.injective h)
    simp [hxy, hexy]

/-! ### Block 2: Tilted state `γ_t` properties and KMS-intertwined dressed operators -/

private noncomputable def dressedE {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (J_t : Matrix n n ℂ) (μ : ℝ)
    (P : Matrix n n ℂ) : Matrix n n ℂ :=
  J_t * gaussSmear hH μ (J_t⁻¹ * P * J_t) * J_t⁻¹

private noncomputable def dressedE' {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (J_t : Matrix n n ℂ) (μ : ℝ)
    (P : Matrix n n ℂ) : Matrix n n ℂ :=
  (J_tᴴ)⁻¹ *
    (NormedSpace.exp H * gaussSmear hH μ (J_t⁻¹ * P * J_t) * NormedSpace.exp (-H)) *
    J_tᴴ

private lemma tiltedGamma_psd_and_trace {n : Type*} [Fintype n] [DecidableEq n]
    (ρ₀ A F Ω : Matrix n n ℂ) (hA : A.IsHermitian) (hρ₀ : ρ₀ = F * (Ω * Ωᴴ) * Fᴴ)
    (t : ℝ) (hZ : 0 < tiltedZ ρ₀ A t) :
    (tiltedGamma ρ₀ A F Ω t).PosSemidef ∧ (tiltedGamma ρ₀ A F Ω t).trace.re = 1 := by
  let Ψ := tiltedPsi ρ₀ A F Ω t
  have hpsd : (tiltedGamma ρ₀ A F Ω t).PosSemidef := by
    unfold tiltedGamma
    simpa using posSemidef_conjTranspose_mul_self Ψᴴ
  have htr : (tiltedGamma ρ₀ A F Ω t).trace.re = 1 := by
    unfold tiltedGamma
    have hcomm : (Ψ * Ψᴴ).trace = (Ψᴴ * Ψ).trace := trace_mul_comm Ψ Ψᴴ
    rw [hcomm, ← hsNorm_sq, hsNorm_tiltedPsi_eq_one ρ₀ A F Ω hA hρ₀ t hZ, one_pow]
  exact ⟨hpsd, htr⟩

private lemma dressedE_kms_intertwine {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H A F : Matrix n n ℂ} (hH : H.IsHermitian) (hF : IsUnit F) (t μ : ℝ)
    (P : Matrix n n ℂ) :
    let Ω := psdSqrt (gibbsState H)
    let ρ₀ := F * gibbsState H * Fᴴ
    let J_t := tiltedJ A F t
    let γ := tiltedGamma ρ₀ A F Ω t
    dressedE hH J_t μ P * γ = γ * dressedE' hH J_t μ P := by
  intro Ω ρ₀ J_t γ
  have hJt_unit : IsUnit J_t := (Matrix.isUnit_exp _).mul hF
  have hJt_inv_mul : J_t⁻¹ * J_t = 1 :=
    Matrix.nonsing_inv_mul J_t ((Matrix.isUnit_iff_isUnit_det J_t).mp hJt_unit)
  have hJth_unit : IsUnit J_tᴴ := by
    rcases hJt_unit with ⟨u, hu⟩
    rw [← hu]
    refine (⟨(u : Matrix n n ℂ)ᴴ, ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)ᴴ, ?_, ?_⟩ :
      (Matrix n n ℂ)ˣ).isUnit
    · rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
    · rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  have hJth_mul_inv : J_tᴴ * (J_tᴴ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J_tᴴ ((Matrix.isUnit_iff_isUnit_det J_tᴴ).mp hJth_unit)
  have hΩsq : Ω * Ωᴴ = (((gibbsPartition H)⁻¹ : ℝ) : ℂ) • NormedSpace.exp (-H) := by
    dsimp only [Ω]
    rw [psdSqrt_gibbsState_mul_self hH]
    unfold gibbsState
    simp
  have hγ_form : γ =
      ((((Real.sqrt (tiltedZ ρ₀ A t))⁻¹ ^ 2 * (gibbsPartition H)⁻¹ : ℝ) : ℂ)) •
        (J_t * NormedSpace.exp (-H) * J_tᴴ) := by
    change ((((Real.sqrt (tiltedZ ρ₀ A t))⁻¹ : ℝ) : ℂ) • (J_t * Ω)) *
        ((((Real.sqrt (tiltedZ ρ₀ A t))⁻¹ : ℝ) : ℂ) • (J_t * Ω))ᴴ = _
    have hJΩ : (J_t * Ω) * (J_t * Ω)ᴴ =
        (((gibbsPartition H)⁻¹ : ℝ) : ℂ) • (J_t * NormedSpace.exp (-H) * J_tᴴ) := by
      rw [conjTranspose_mul]
      calc (J_t * Ω) * (Ωᴴ * J_tᴴ) = J_t * (Ω * Ωᴴ) * J_tᴴ := by simp only [Matrix.mul_assoc]
        _ = (((gibbsPartition H)⁻¹ : ℝ) : ℂ) • (J_t * NormedSpace.exp (-H) * J_tᴴ) := by
            rw [hΩsq]; simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, hJΩ, smul_smul, smul_smul]
    congr 1
    push_cast; ring
  rw [hγ_form]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  dsimp only [dressedE, dressedE']
  let G_P := gaussSmear hH μ (J_t⁻¹ * P * J_t)
  have hexp_cancel : NormedSpace.exp (-H) * NormedSpace.exp H = 1 := by
    have hc : Commute (-H) H := (Commute.refl H).neg_left
    rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]
  have hlhs : (J_t * G_P * J_t⁻¹) * (J_t * NormedSpace.exp (-H) * J_tᴴ) =
      J_t * G_P * NormedSpace.exp (-H) * J_tᴴ := by
    calc (J_t * G_P * J_t⁻¹) * (J_t * NormedSpace.exp (-H) * J_tᴴ)
        = J_t * G_P * (J_t⁻¹ * J_t) * NormedSpace.exp (-H) * J_tᴴ := by
          simp only [Matrix.mul_assoc]
      _ = J_t * G_P * NormedSpace.exp (-H) * J_tᴴ := by rw [hJt_inv_mul, Matrix.mul_one]
  have hrhs : (J_t * NormedSpace.exp (-H) * J_tᴴ) *
      ((J_tᴴ)⁻¹ * (NormedSpace.exp H * G_P * NormedSpace.exp (-H)) * J_tᴴ) =
      J_t * G_P * NormedSpace.exp (-H) * J_tᴴ := by
    calc (J_t * NormedSpace.exp (-H) * J_tᴴ) *
          ((J_tᴴ)⁻¹ * (NormedSpace.exp H * G_P * NormedSpace.exp (-H)) * J_tᴴ)
        = J_t * NormedSpace.exp (-H) * (J_tᴴ * (J_tᴴ)⁻¹) *
            (NormedSpace.exp H * G_P * NormedSpace.exp (-H)) * J_tᴴ := by
          simp only [Matrix.mul_assoc]
      _ = J_t * (NormedSpace.exp (-H) * NormedSpace.exp H) * G_P *
            NormedSpace.exp (-H) * J_tᴴ := by
          rw [hJth_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = J_t * G_P * NormedSpace.exp (-H) * J_tᴴ := by
          rw [hexp_cancel, Matrix.mul_one]
  exact hlhs.trans hrhs.symm

private lemma supportedOn_ball_allShells {D d : ℕ} {Λ : Finset (Site D)}
    (x : Site D) (R_b : ℕ) {W : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hsupp : SupportedOn (Λ.filter fun y => siteDist y x ≤ R_b) W)
    (hnorm : opNorm W ≤ 1) :
    HasAllShellWeights (fun _ : Unit => x) (fun _ => 1)
      (fun lam => Real.exp (lam * (R_b : ℝ))) W := by
  intro lam _hlam
  let r₀ : Fin (R_b + 1) := ⟨R_b, Nat.lt_succ_self R_b⟩
  refine ⟨R_b, fun _ r => if r = r₀ then W else 0, ?_, ?_, ?_⟩
  · simp only [Fintype.sum_unique]
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro _ r
    dsimp only
    split_ifs with hr
    · subst hr; exact hsupp
    · exact SupportedOn.zero _
  · intro _ r
    dsimp only
    split_ifs with hr
    · subst hr
      have h1 : Real.exp (lam * (R_b : ℝ)) * 1 * Real.exp (-(lam * (r₀.val : ℝ))) = 1 := by
        dsimp only [r₀]
        rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rwa [h1]
    · change ‖(0 : Matrix _ _ ℂ)‖ ≤ _
      rw [norm_zero]; positivity

private lemma stateVar_eq_hsNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    {γ A : Matrix n n ℂ} (hγ : γ.PosSemidef) (hγ1 : γ.trace.re = 1) (hA : A.IsHermitian) :
    let A_c := A - (((γ * A).trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ)
    let S_γ := CFC.sqrt γ
    (hsNorm (A_c * S_γ)) ^ 2 = stateVar γ A := by
  intro A_c S_γ
  have hγ_nn : (0 : Matrix n n ℂ) ≤ γ := hγ.nonneg
  have hS_herm : S_γ.IsHermitian := (CFC.sqrt_nonneg γ).posSemidef.isHermitian
  have hSS : S_γ * S_γ = γ := CFC.sqrt_mul_sqrt_self γ hγ_nn
  have hAc_herm : A_c.IsHermitian := by
    change A_cᴴ = A_c
    dsimp only [A_c]
    rw [conjTranspose_sub, hA.eq, conjTranspose_smul, conjTranspose_one]
    simp
  rw [hsNorm_sq]
  have hcyc : ((A_c * S_γ)ᴴ * (A_c * S_γ)).trace = (γ * (A_c * A_c)).trace := by
    calc ((A_c * S_γ)ᴴ * (A_c * S_γ)).trace
        = ((S_γ * A_c) * (A_c * S_γ)).trace := by rw [conjTranspose_mul, hS_herm.eq, hAc_herm.eq]
      _ = (S_γ * (S_γ * (A_c * A_c))).trace := by
          rw [show (S_γ * A_c) * (A_c * S_γ) = (S_γ * (A_c * A_c)) * S_γ by
            simp only [Matrix.mul_assoc], trace_mul_comm]
      _ = (γ * (A_c * A_c)).trace := by rw [← Matrix.mul_assoc S_γ S_γ, hSS]
  rw [hcyc]
  let m := (γ * A).trace.re
  have hexp : γ * (A_c * A_c) =
      γ * (A * A) - ((2 * m : ℝ) : ℂ) • (γ * A) + ((m ^ 2 : ℝ) : ℂ) • γ := by
    dsimp only [A_c, m]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hexp, trace_add, trace_sub, trace_smul, trace_smul]
  simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hγ1]
  unfold stateVar
  dsimp only [m]
  ring

/-! ### Block 3: Local ball eigenvalue floor (Step 2 of Lemma 8.3) -/

private def diagUnit {m : Type*} [DecidableEq m] (a : m) : Matrix m m ℂ :=
  diagonal fun b => if b = a then 1 else 0

private lemma diagUnit_props {m : Type*} [Fintype m] [DecidableEq m] (a : m) :
    (diagUnit a).IsHermitian ∧
    diagUnit a * diagUnit a = diagUnit a ∧
    (diagUnit a).trace = 1 ∧
    opNorm (diagUnit a) ≤ 1 := by
  have hherm : (diagUnit a).IsHermitian := by
    change (diagUnit a)ᴴ = diagUnit a
    unfold diagUnit
    rw [diagonal_conjTranspose]
    congr 1; funext b; simp only [Pi.star_apply]; split_ifs <;> simp
  have hmul : diagUnit a * diagUnit a = diagUnit a := by
    unfold diagUnit
    rw [diagonal_mul_diagonal]
    congr 1; funext b; split_ifs <;> simp
  have htr : (diagUnit a).trace = 1 := by
    unfold diagUnit
    simp [Matrix.trace]
  have hnorm : opNorm (diagUnit a) ≤ 1 := by
    refine (opNorm_le_hsNorm _).trans ?_
    have hsq : (hsNorm (diagUnit a)) ^ 2 = 1 := by
      rw [hsNorm_sq, hherm.eq, hmul, htr, Complex.one_re]
    have h1 : hsNorm (diagUnit a) = 1 := by
      nlinarith [hsNorm_nonneg (diagUnit a)]
    exact h1.le
  exact ⟨hherm, hmul, htr, hnorm⟩

private lemma eig_floor_of_rank1_floor {D d : ℕ} {Λ S : Finset (Site D)}
    {γ : Matrix (Config Λ d) (Config Λ d) ℂ} {c_eig : ℝ}
    {O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ}
    (hO_loc : O_loc.IsHermitian)
    (hrank1_floor : ∀ (P_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ),
      P_loc.IsHermitian → P_loc * P_loc = P_loc → P_loc.trace = 1 → opNorm P_loc ≤ 1 →
      c_eig ≤ (γ * embedLocal S P_loc).trace.re) :
    c_eig * (O_loc * O_loc).trace.re ≤
      (γ * (embedLocal S O_loc * embedLocal S O_loc)).trace.re := by
  let U_O : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ :=
    (hO_loc.eigenvectorUnitary : Matrix _ _ ℂ)
  have hUstar_mul : U_Oᴴ * U_O = 1 := Unitary.coe_star_mul_self hO_loc.eigenvectorUnitary
  have hU_norm : opNorm U_O ≤ 1 := opNorm_le_one_of_conjTranspose_mul_self hUstar_mul
  let P_a : Config (S ∩ Λ) d → Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ :=
    fun a => U_O * diagUnit a * U_Oᴴ
  have hPa_props : ∀ a : Config (S ∩ Λ) d,
      (P_a a).IsHermitian ∧ P_a a * P_a a = P_a a ∧ (P_a a).trace = 1 ∧ opNorm (P_a a) ≤ 1 := by
    intro a
    rcases diagUnit_props a with ⟨hdh, hdm, hdt, hdn⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (U_O * diagUnit a * U_Oᴴ)ᴴ = U_O * diagUnit a * U_Oᴴ
      simp [conjTranspose_mul, hdh.eq, Matrix.mul_assoc]
    · dsimp only [P_a]
      calc (U_O * diagUnit a * U_Oᴴ) * (U_O * diagUnit a * U_Oᴴ)
          = U_O * (diagUnit a * ((U_Oᴴ * U_O) * diagUnit a)) * U_Oᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U_O * diagUnit a * U_Oᴴ := by rw [hUstar_mul, Matrix.one_mul, hdm]
    · dsimp only [P_a]
      rw [trace_mul_comm, ← Matrix.mul_assoc, hUstar_mul, Matrix.one_mul, hdt]
    · dsimp only [P_a]
      unfold opNorm at hU_norm hdn ⊢
      calc ‖U_O * diagUnit a * U_Oᴴ‖ ≤ (‖U_O‖ * ‖diagUnit a‖) * ‖U_Oᴴ‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (1 * 1) * 1 := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul
              (mul_le_mul hU_norm hdn (norm_nonneg _) zero_le_one)
              hU_norm (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
  have hO_spec : O_loc = U_O * diagonal (fun a => ((hO_loc.eigenvalues a : ℝ) : ℂ)) * U_Oᴴ := by
    conv_lhs => rw [hO_loc.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, U_O, Function.comp_def, star_eq_conjTranspose]
  have hOO_decomp : O_loc * O_loc =
      ∑ a : Config (S ∩ Λ) d, (((hO_loc.eigenvalues a ^ 2 : ℝ) : ℂ)) • P_a a := by
    have hOO_diag : O_loc * O_loc =
        U_O * diagonal (fun a => ((hO_loc.eigenvalues a ^ 2 : ℝ) : ℂ)) * U_Oᴴ := by
      conv_lhs => rw [hO_spec]
      calc (U_O * diagonal (fun a => ((hO_loc.eigenvalues a : ℝ) : ℂ)) * U_Oᴴ) *
            (U_O * diagonal (fun a => ((hO_loc.eigenvalues a : ℝ) : ℂ)) * U_Oᴴ)
          = U_O * (diagonal (fun a => ((hO_loc.eigenvalues a : ℝ) : ℂ)) *
              ((U_Oᴴ * U_O) * diagonal (fun a => ((hO_loc.eigenvalues a : ℝ) : ℂ)))) * U_Oᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U_O * diagonal (fun a => ((hO_loc.eigenvalues a ^ 2 : ℝ) : ℂ)) * U_Oᴴ := by
            rw [hUstar_mul, Matrix.one_mul, diagonal_mul_diagonal]
            congr 1; congr 1; ext i j
            by_cases hij : i = j
            · subst hij; simp [sq]
            · simp [hij]
    have hdiag_sum : diagonal (fun a => ((hO_loc.eigenvalues a ^ 2 : ℝ) : ℂ)) =
        ∑ a : Config (S ∩ Λ) d, (((hO_loc.eigenvalues a ^ 2 : ℝ) : ℂ)) • diagUnit a := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        rw [diagonal_apply_eq, Finset.sum_eq_single i]
        · simp [diagUnit]
        · intro a _ ha; simp [diagUnit, Ne.symm ha]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [diagonal_apply_ne _ hij]
        symm; apply Finset.sum_eq_zero; intro a _; simp [diagUnit, hij]
    rw [hOO_diag, hdiag_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [P_a]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hOO_tr : (O_loc * O_loc).trace.re = ∑ a : Config (S ∩ Λ) d, (hO_loc.eigenvalues a) ^ 2 := by
    rw [hOO_decomp, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [trace_smul, (hPa_props a).2.2.1, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hemb_OO : embedLocal S O_loc * embedLocal S O_loc =
      ∑ a : Config (S ∩ Λ) d, (((hO_loc.eigenvalues a ^ 2 : ℝ) : ℂ)) • embedLocal S (P_a a) := by
    rw [embedLocal_mul, hOO_decomp]
    classical
    have hlin : ∀ (s : Finset (Config (S ∩ Λ) d)),
        embedLocal S (∑ a ∈ s, (((hO_loc.eigenvalues a ^ 2 : ℝ) : ℂ)) • P_a a) =
          ∑ a ∈ s, (((hO_loc.eigenvalues a ^ 2 : ℝ) : ℂ)) • embedLocal S (P_a a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => ext p q; simp [embedLocal]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        ext p q; simp only [embedLocal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> ring
    exact hlin Finset.univ
  rw [hOO_tr, hemb_OO, Finset.mul_sum, Finset.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rcases hPa_props a with ⟨h1, h2, h3, h4⟩
  calc c_eig * (hO_loc.eigenvalues a) ^ 2
      = (hO_loc.eigenvalues a) ^ 2 * c_eig := mul_comm _ _
    _ ≤ (hO_loc.eigenvalues a) ^ 2 * (γ * embedLocal S (P_a a)).trace.re :=
        mul_le_mul_of_nonneg_left (hrank1_floor (P_a a) h1 h2 h3 h4) (sq_nonneg _)

private theorem lem_8_3_local_eig_floor
    (D d p R_H maxDeg R_A m_max L_max : ℕ) (J_H J_A : ℝ)
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hJH : 0 ≤ J_H) (_hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + 2) J_H) :
    ∃ c_eig : ℝ, 0 < c_eig ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
        (geom : ArmGeometry Λ p) (B : SiteBasis d)
        (A : ArmCanonicalField geom B R_A L_max J_A)
        (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        mF ≤ m_max →
        (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
        let F := (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod
        let Ω := psdSqrt (gibbsState H.total)
        let ρ₀ := F * gibbsState H.total * Fᴴ
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∀ (x : Site D),
          let S := Λ.filter fun y => siteDist y x ≤ 2 * R_A
          ∀ (O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ),
            O_loc.IsHermitian →
            c_eig * (O_loc * O_loc).trace.re ≤
              (tiltedGamma ρ₀ A.toMatrix F Ω t *
                (embedLocal S O_loc * embedLocal S O_loc)).trace.re := by
  have hd0 : 0 < d := by omega
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let L_cap : ℕ := p * L_max
  let J_cap : ℝ := max J_A 1
  have hJcap_nn : 0 ≤ J_cap := by positivity
  let prof0 : ℝ → ℝ := fieldProfile D d R_A
  have hprof0_pos : ∀ lam, 0 < lam → 0 < prof0 lam := fun _ hlam => fieldProfile_pos hd0 hlam
  let prof_ball2 : ℝ → ℝ := fun lam => Real.exp (lam * ((2 * R_A : ℕ) : ℝ))
  have hprof_ball2_pos : ∀ lam, 0 < lam → 0 < prof_ball2 lam := fun _ _ => Real.exp_pos _
  -- Build uniform profiles for `E_op μ W` and `E_op μ W - W` (`0 < μ ≤ 1`):
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_ball2 hJcap_nn hprof0_pos hprof_ball2_pos
    with ⟨_, prof_Q2, _, hprof_Q2_pos, hconj_Q2⟩
  rcases gaussSmear_allShells_unif hd0 hLoc prof_Q2 hprof_Q2_pos
    with ⟨prof_GS2, hprof_GS2_pos, hgs2⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_GS2 hJcap_nn hprof0_pos hprof_GS2_pos
    with ⟨_, prof_E2, _, hprof_E2_pos, hconj_E2⟩
  rcases gaussSmear_sub_self_allShells hd0 hJH hLoc prof_Q2 hprof_Q2_pos
    with ⟨prof_GSdiff2, hprof_GSdiff2_pos, hgsdiff2⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_GSdiff2 hJcap_nn hprof0_pos hprof_GSdiff2_pos
    with ⟨_, prof_Ediff2, _, hprof_Ediff2_pos, hconj_Ediff2⟩
  let C_E2 : ℝ := prof_E2 1 / (1 - Real.exp (-1))
  let C_diff2 : ℝ := prof_Ediff2 1 / (1 - Real.exp (-1))
  have hCE2_pos : 0 < C_E2 := by
    have := hprof_E2_pos 1 zero_lt_one; dsimp only [C_E2]; positivity
  have hCdiff2_pos : 0 < C_diff2 := by
    have := hprof_Ediff2_pos 1 zero_lt_one; dsimp only [C_diff2]; positivity
  let N_ball_max : ℝ := (d : ℝ) ^ ((4 * R_A + 1) ^ D)
  let c_ball0 : ℝ := 1 / N_ball_max
  have hc_ball0_pos : 0 < c_ball0 := by dsimp only [c_ball0, N_ball_max]; positivity
  let μ₀ : ℝ := min 1 (c_ball0 / (2 * ((1 + C_E2) * C_diff2 + 1)))
  have hμ₀_pos : 0 < μ₀ := lt_min zero_lt_one (by positivity)
  have hμ₀_le1 : μ₀ ≤ 1 := min_le_left _ _
  -- Build profile for `E'_op μ₀ W` at fixed `μ₀ > 0`:
  rcases exp_conj_gaussSmear_allShells hd0 hLoc μ₀ hμ₀_pos prof_Q2 hprof_Q2_pos
    with ⟨prof_expGS2, hprof_expGS2_pos, hexpgs2⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_expGS2 hJcap_nn hprof0_pos hprof_expGS2_pos
    with ⟨_, prof_E'2, _, hprof_E'2_pos, hconj_E'2⟩
  let C_E'2 : ℝ := prof_E'2 1 / (1 - Real.exp (-1))
  have hCE'2_pos : 0 < C_E'2 := by
    have := hprof_E'2_pos 1 zero_lt_one; dsimp only [C_E'2]; positivity
  let c_eig : ℝ := (c_ball0 / (2 * (C_E'2 * C_E2 + 1))) ^ 2
  have hc_eig_pos : 0 < c_eig := by dsimp only [c_eig]; positivity
  refine ⟨c_eig, hc_eig_pos, ?_⟩
  intro Λ H geom B A mF Fgens hrange hstr hdeg hmF hFgens F Ω ρ₀ t ht0 ht1 x S O_loc hO_loc
  have hne_cfg : Nonempty (Config Λ d) := config_nonempty hd0 Λ
  have hne_loc : Nonempty (Config (S ∩ Λ) d) := config_nonempty hd0 (S ∩ Λ)
  have hH : H.total.IsHermitian := H.total_isHermitian
  have hA_herm : A.toMatrix.IsHermitian := armCanonicalField_isHermitian A
  have hL_le : L_max ≤ L_cap := by
    dsimp only [L_cap]; simpa using Nat.mul_le_mul_right L_max hp
  have hJA_le : J_A ≤ J_cap := le_max_left J_A 1
  have hF_adm_m : IsAdmissibleLineEvol geom m_max L_cap prof0 J_cap F :=
    (isAdmissibleLineEvol_of_boundedArmGens geom Fgens hFgens).mono
      hmF hL_le (fun _ _ => le_rfl) hJA_le
  have hF_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap F :=
    hF_adm_m.mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
  have hF_unit : IsUnit F :=
    (hF_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le)).1
  have hexpAt_adm : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
      (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A.toMatrix))) :=
    IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
      ((A.totScalar : ℝ) : ℂ) A.totCenter A.totWeight
      (fun q => ⟨q.1, A.totCenter_mem_K q⟩) A.totLevel_bound
      (fun q => ⟨abs_nonneg _,
        (((A.arm q.1).coeff_bound q.2).trans (A.arm_coeff q.1)).trans hJA_le⟩)
      (armCanonicalField_allShells A)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
  let J_t := tiltedJ A.toMatrix F t
  have hJt_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap J_t :=
    (hexpAt_adm.mul hF_adm_m).mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
  rcases hJt_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le) with ⟨hJt_unit, hJtinv_adm⟩
  rcases hJt_adm.isUnit_conjTranspose_and_inv (fun lam hlam => (hprof0_pos lam hlam).le)
    with ⟨hJth_unit, hJthinv_adm⟩
  have hJt_mul_inv : J_t * J_t⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J_t ((Matrix.isUnit_iff_isUnit_det J_t).mp hJt_unit)
  have hJt_inv_mul : J_t⁻¹ * J_t = 1 :=
    Matrix.nonsing_inv_mul J_t ((Matrix.isUnit_iff_isUnit_det J_t).mp hJt_unit)
  have hJtinv_inv : (J_t⁻¹)⁻¹ = J_t := Matrix.inv_eq_right_inv hJt_inv_mul
  have hJth_inv_mul : (J_tᴴ)⁻¹ * J_tᴴ = 1 :=
    Matrix.nonsing_inv_mul J_tᴴ ((Matrix.isUnit_iff_isUnit_det J_tᴴ).mp hJth_unit)
  have hJthinv_inv : ((J_tᴴ)⁻¹)⁻¹ = J_tᴴ := Matrix.inv_eq_right_inv hJth_inv_mul
  have hρ₀_eq : ρ₀ = F * (Ω * Ωᴴ) * Fᴴ := by
    dsimp only [ρ₀, Ω]
    rw [@psdSqrt_gibbsState_mul_self _ _ _ hne_cfg _ hH]
  have hZt : 0 < tiltedZ ρ₀ A.toMatrix t :=
    @tiltedZ_pos _ _ _ hne_cfg _ _ _ hH hA_herm hF_unit t
  let γ := tiltedGamma ρ₀ A.toMatrix F Ω t
  rcases tiltedGamma_psd_and_trace ρ₀ A.toMatrix F Ω hA_herm hρ₀_eq t hZt with ⟨hγ_psd, hγ_tr1⟩
  -- Step 2a: Prove `c_eig ≤ (γ * P).trace.re` for every local rank-1 Hermitian projection `P_loc`!
  have hrank1_floor : ∀ (P_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ),
      P_loc.IsHermitian → P_loc * P_loc = P_loc → P_loc.trace = 1 → opNorm P_loc ≤ 1 →
      c_eig ≤ (γ * embedLocal S P_loc).trace.re := by
    intro P_loc hPh hPidem hPtr hPnorm
    let P := embedLocal S P_loc
    have hP_herm : P.IsHermitian := by
      change Pᴴ = P; dsimp only [P]; rw [embedLocal_conjTranspose, hPh.eq]
    have hP_idem : P * P = P := by dsimp only [P]; rw [embedLocal_mul, hPidem]
    have hP_norm : opNorm P ≤ 1 := (opNorm_embedLocal_le S P_loc).trans hPnorm
    let N_S : ℕ := Fintype.card (Config (S ∩ Λ) d)
    have hNS_pos : 0 < N_S := @Fintype.card_pos _ _ hne_loc
    have hNS_le : (N_S : ℝ) ≤ N_ball_max := by
      have hcard_cfg : N_S = d ^ (S ∩ Λ).card := by
        simp [N_S, Fintype.card_pi, Fintype.card_fin]
      have hcard_S : (S ∩ Λ).card ≤ (4 * R_A + 1) ^ D := by
        have h1 : (S ∩ Λ).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        have h2 := card_ball_le Λ x (2 * R_A)
        have h4 : 2 * (2 * R_A) + 1 = 4 * R_A + 1 := by ring
        rw [h4] at h2
        exact h1.trans h2
      rw [hcard_cfg]
      have hnat : d ^ (S ∩ Λ).card ≤ d ^ ((4 * R_A + 1) ^ D) :=
        Nat.pow_le_pow_right hd0 hcard_S
      dsimp only [N_ball_max]
      exact_mod_cast hnat
    have hc_ball_le : c_ball0 ≤ 1 / (N_S : ℝ) := by
      dsimp only [c_ball0]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hNS_pos) hNS_le
    -- Twirl `P_loc` over `weylBasis (Config (S ∩ Λ) d)`:
    have hex_W : ∃ p : Fin N_S × Fin N_S,
        let W := embedLocal S (@weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p)
        c_ball0 ≤ (W * γ * Wᴴ * P).trace.re := by
      let f_tw : Fin N_S × Fin N_S → ℝ := fun p =>
        let W := embedLocal S (@weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p)
        (W * γ * Wᴴ * P).trace.re
      have hsum_tw : ∑ p : Fin N_S × Fin N_S, f_tw p = (N_S : ℝ) := by
        have hterm : ∀ p : Fin N_S × Fin N_S,
            f_tw p = (γ * (embedLocal S
              ((@weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p)ᴴ * P_loc *
                (@weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p)))).trace.re := by
          intro p
          let U_p := @weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p
          let W := embedLocal S U_p
          have hcyc : (W * γ * Wᴴ * P).trace = (γ * (Wᴴ * P * W)).trace := by
            calc (W * γ * Wᴴ * P).trace = (W * (γ * Wᴴ * P)).trace := by simp [Matrix.mul_assoc]
              _ = ((γ * Wᴴ * P) * W).trace := trace_mul_comm _ _
              _ = (γ * (Wᴴ * P * W)).trace := by simp [Matrix.mul_assoc]
          have hemb : Wᴴ * P * W = embedLocal S (U_pᴴ * P_loc * U_p) := by
            dsimp only [W, P]
            rw [embedLocal_conjTranspose, embedLocal_mul, embedLocal_mul]
          dsimp only [f_tw]
          rw [hcyc, hemb]
        simp_rw [hterm]
        have hlin_emb : ∀ (s : Finset (Fin N_S × Fin N_S))
            (g : Fin N_S × Fin N_S → Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ),
            embedLocal S (∑ p ∈ s, g p) = ∑ p ∈ s, embedLocal S (g p) := by
          intro s g
          classical
          induction s using Finset.induction_on with
          | empty => ext p₀ q₀; simp [embedLocal]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
            ext p₀ q₀; simp only [embedLocal, Matrix.add_apply]; split_ifs <;> simp
        have htwirl := @weylBasis_twirl (Config (S ∩ Λ) d) _ _ hne_loc P_loc
        rw [hPtr, mul_one] at htwirl
        have hsum_re : ∑ p : Fin N_S × Fin N_S,
            (γ * embedLocal S
              ((@weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p)ᴴ * P_loc *
                (@weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p))).trace.re =
            (γ * embedLocal S (∑ p : Fin N_S × Fin N_S,
              (@weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p)ᴴ * P_loc *
                (@weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p))).trace.re := by
          rw [hlin_emb, Finset.mul_sum, trace_sum, Complex.re_sum]
        rw [hsum_re, htwirl]
        have hsm_emb : embedLocal S ((N_S : ℂ) • (1 : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ)) =
            (N_S : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) := by
          have h1 : embedLocal (Λ := Λ) S
              ((N_S : ℂ) • (1 : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ)) =
              (N_S : ℂ) • embedLocal (Λ := Λ) S
                (1 : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ) := by
            ext p₀ q₀; simp only [embedLocal, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
          rw [h1, embedLocal_one]
        rw [hsm_emb, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
        have hN_cast : (N_S : ℂ) = ((N_S : ℝ) : ℂ) := by norm_cast
        rw [hN_cast, Complex.re_ofReal_mul, hγ_tr1, mul_one]
      by_contra hall
      have hall' : ∀ p : Fin N_S × Fin N_S, f_tw p < c_ball0 := fun p =>
        lt_of_not_ge fun hge => hall ⟨p, hge⟩
      have hcard_prod : ((Finset.univ : Finset (Fin N_S × Fin N_S)).card : ℝ) = (N_S : ℝ) ^ 2 := by
        simp [sq]
      have hne_univ : (Finset.univ : Finset (Fin N_S × Fin N_S)).Nonempty :=
        ⟨(⟨0, hNS_pos⟩, ⟨0, hNS_pos⟩), Finset.mem_univ _⟩
      have hlt : ∑ p : Fin N_S × Fin N_S, f_tw p < ∑ _p : Fin N_S × Fin N_S, (1 / (N_S : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne_univ fun p _ => (hall' p).trans_le hc_ball_le
      rw [hsum_tw, Finset.sum_const, nsmul_eq_mul, hcard_prod] at hlt
      have hNS_ne : (N_S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNS_pos).ne'
      have heq_rhs : (N_S : ℝ) ^ 2 * (1 / (N_S : ℝ)) = (N_S : ℝ) := by field_simp
      linarith
    rcases hex_W with ⟨p_w, hW_floor⟩
    let W := embedLocal S (@weylBasis (Config (S ∩ Λ) d) _ _ hne_loc p_w)
    have hW_supp : SupportedOn S W := supportedOn_embedLocal S _
    have hW_norm : opNorm W ≤ 1 :=
      (opNorm_embedLocal_le S _).trans (@opNorm_weylBasis_le_one (Config (S ∩ Λ) d) _ _ hne_loc p_w)
    have hW_sh : HasAllShellWeights (fun _ : Unit => x) (fun _ => 1) prof_ball2 W :=
      supportedOn_ball_allShells x (2 * R_A) hW_supp hW_norm
    let Q := J_t⁻¹ * W * J_t
    have hQ_sh : HasAllShellWeights (fun _ : Unit => x) (fun _ => 1) prof_Q2 Q := by
      have hQeq : Q = J_t⁻¹ * W * (J_t⁻¹)⁻¹ := by dsimp only [Q]; rw [hJtinv_inv]
      rw [hQeq]
      exact (hconj_Q2 geom (fun _ => x) (fun _ => 1) W J_t⁻¹ hJtinv_adm).2 hW_sh
    let E₀ := dressedE hH J_t μ₀ W
    let E'₀ := dressedE' hH J_t μ₀ W
    have hE₀_sh : HasAllShellWeights (fun _ : Unit => x) (fun _ => 1) prof_E2 E₀ :=
      (hconj_E2 geom (fun _ => x) (fun _ => 1) _ J_t hJt_adm).2
        (hgs2 H hrange hstr hdeg (fun _ => x) (fun _ => 1) (fun _ => zero_le_one)
          hμ₀_pos hμ₀_le1 Q hQ_sh)
    have hE₀_norm : opNorm E₀ ≤ C_E2 := by
      have h1 := (hE₀_sh 1 zero_lt_one).opNorm_le_sum_weights (fun _ => zero_le_one)
        (hprof_E2_pos 1 zero_lt_one).le zero_lt_one
      simpa [C_E2] using h1
    have hEdiff_norm : opNorm (E₀ - W) ≤ C_diff2 * μ₀ := by
      have hJQ : J_t * Q * J_t⁻¹ = W := by
        dsimp only [Q]
        calc J_t * (J_t⁻¹ * W * J_t) * J_t⁻¹
            = (J_t * J_t⁻¹) * W * (J_t * J_t⁻¹) := by simp only [Matrix.mul_assoc]
          _ = W := by rw [hJt_mul_inv, Matrix.one_mul, Matrix.mul_one]
      have hsm_eq : ((μ₀⁻¹ : ℝ) : ℂ) • (E₀ - W) =
          J_t * (((μ₀⁻¹ : ℝ) : ℂ) • (gaussSmear hH μ₀ Q - Q)) * J_t⁻¹ := by
        dsimp only [E₀, dressedE, Q]
        conv_lhs => arg 2; arg 2; rw [← hJQ]
        dsimp only [Q]
        simp only [← Matrix.mul_sub, ← Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hdiff_sh : HasAllShellWeights (fun _ : Unit => x) (fun _ => 1) prof_Ediff2
          (((μ₀⁻¹ : ℝ) : ℂ) • (E₀ - W)) := by
        rw [hsm_eq]
        exact (hconj_Ediff2 geom (fun _ => x) (fun _ => 1) _ J_t hJt_adm).2
          (hgsdiff2 H hrange hstr hdeg (fun _ => x) (fun _ => 1) (fun _ => zero_le_one)
            hμ₀_pos hμ₀_le1 Q hQ_sh)
      have h1 := (hdiff_sh 1 zero_lt_one).opNorm_le_sum_weights (fun _ => zero_le_one)
        (hprof_Ediff2_pos 1 zero_lt_one).le zero_lt_one
      simp only [Fintype.sum_unique, mul_one] at h1
      have hrec : E₀ - W = ((μ₀ : ℝ) : ℂ) • (((μ₀⁻¹ : ℝ) : ℂ) • (E₀ - W)) := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hμ₀_pos.ne',
          Complex.ofReal_one, one_smul]
      conv_lhs => rw [hrec]
      unfold opNorm at h1 ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ₀_pos.le]
      calc μ₀ * ‖((μ₀⁻¹ : ℝ) : ℂ) • (E₀ - W)‖ ≤ μ₀ * C_diff2 :=
            mul_le_mul_of_nonneg_left h1 hμ₀_pos.le
        _ = C_diff2 * μ₀ := mul_comm _ _
    have hE'₀_norm : opNorm E'₀ ≤ C_E'2 := by
      have hE'eq : E'₀ = (J_tᴴ)⁻¹ *
          (NormedSpace.exp H.total * gaussSmear hH μ₀ Q * NormedSpace.exp (-H.total)) *
          ((J_tᴴ)⁻¹)⁻¹ := by
        dsimp only [E'₀, dressedE', Q]; rw [hJthinv_inv]
      have hE'_sh : HasAllShellWeights (fun _ : Unit => x) (fun _ => 1) prof_E'2 E'₀ := by
        rw [hE'eq]
        exact (hconj_E'2 geom (fun _ => x) (fun _ => 1) _ (J_tᴴ)⁻¹ hJthinv_adm).2
          (hexpgs2 H hrange hstr hdeg (fun _ => x) (fun _ => 1) (fun _ => zero_le_one) Q hQ_sh)
      have h1 := (hE'_sh 1 zero_lt_one).opNorm_le_sum_weights (fun _ => zero_le_one)
        (hprof_E'2_pos 1 zero_lt_one).le zero_lt_one
      simpa [C_E'2] using h1
    -- Perturbation bound `|(W γ Wᴴ P).trace.re - (E₀ γ E₀ᴴ P).trace.re| ≤ c_ball0 / 2`:
    have hE₀_floor : c_ball0 / 2 ≤ (E₀ * γ * E₀ᴴ * P).trace.re := by
      have hdiff_tr : (W * γ * Wᴴ * P).trace - (E₀ * γ * E₀ᴴ * P).trace =
          (γ * (Wᴴ * P * (W - E₀))).trace + (γ * ((W - E₀)ᴴ * P * E₀)).trace := by
        have hsplit : W * γ * Wᴴ * P - E₀ * γ * E₀ᴴ * P =
            (W - E₀) * (γ * Wᴴ * P) + E₀ * (γ * (W - E₀)ᴴ * P) := by
          simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
        rw [← trace_sub, hsplit, trace_add, trace_mul_comm (W - E₀), trace_mul_comm E₀]
        simp only [Matrix.mul_assoc]
      have hb1 : ‖(γ * (Wᴴ * P * (W - E₀))).trace‖ ≤ C_diff2 * μ₀ := by
        refine (abs_trace_psd_mul_le hγ_psd _).trans ?_
        rw [hγ_tr1, mul_one]
        unfold opNorm at hW_norm hP_norm hEdiff_norm ⊢
        calc ‖Wᴴ * P * (W - E₀)‖ ≤ ‖Wᴴ * P‖ * ‖W - E₀‖ := norm_mul_le _ _
          _ ≤ (‖Wᴴ‖ * ‖P‖) * ‖E₀ - W‖ := by
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (1 * 1) * (C_diff2 * μ₀) := by
              rw [Matrix.l2_opNorm_conjTranspose]
              exact mul_le_mul (mul_le_mul hW_norm hP_norm (norm_nonneg _) zero_le_one)
                hEdiff_norm (norm_nonneg _) (by norm_num)
          _ = C_diff2 * μ₀ := by ring
      have hb2 : ‖(γ * ((W - E₀)ᴴ * P * E₀)).trace‖ ≤ C_E2 * (C_diff2 * μ₀) := by
        refine (abs_trace_psd_mul_le hγ_psd _).trans ?_
        rw [hγ_tr1, mul_one]
        unfold opNorm at hP_norm hE₀_norm hEdiff_norm ⊢
        calc ‖(W - E₀)ᴴ * P * E₀‖ ≤ (‖(W - E₀)ᴴ‖ * ‖P‖) * ‖E₀‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ((C_diff2 * μ₀) * 1) * C_E2 := by
              rw [Matrix.l2_opNorm_conjTranspose, norm_sub_rev]
              exact mul_le_mul
                (mul_le_mul hEdiff_norm hP_norm (norm_nonneg _) (by positivity))
                hE₀_norm (norm_nonneg _) (by positivity)
          _ = C_E2 * (C_diff2 * μ₀) := by ring
      have habs_re : |(W * γ * Wᴴ * P).trace.re - (E₀ * γ * E₀ᴴ * P).trace.re| ≤
          c_ball0 / 2 := by
        rw [← Complex.sub_re]
        calc |((W * γ * Wᴴ * P).trace - (E₀ * γ * E₀ᴴ * P).trace).re|
            ≤ ‖(W * γ * Wᴴ * P).trace - (E₀ * γ * E₀ᴴ * P).trace‖ := Complex.abs_re_le_norm _
          _ ≤ ‖(γ * (Wᴴ * P * (W - E₀))).trace‖ + ‖(γ * ((W - E₀)ᴴ * P * E₀)).trace‖ := by
              rw [hdiff_tr]; exact norm_add_le _ _
          _ ≤ (1 + C_E2) * C_diff2 * μ₀ := by linarith
          _ ≤ ((1 + C_E2) * C_diff2 + 1) * (c_ball0 / (2 * ((1 + C_E2) * C_diff2 + 1))) := by
              have hμ_le : μ₀ ≤ c_ball0 / (2 * ((1 + C_E2) * C_diff2 + 1)) := min_le_right _ _
              have h1 : (1 + C_E2) * C_diff2 ≤ (1 + C_E2) * C_diff2 + 1 := by linarith
              exact mul_le_mul h1 hμ_le hμ₀_pos.le (by positivity)
          _ = c_ball0 / 2 := by
              have hden : (1 + C_E2) * C_diff2 + 1 ≠ 0 := by positivity
              field_simp
      linarith [(abs_le.mp habs_re).2, show c_ball0 ≤ (W * γ * Wᴴ * P).trace.re from hW_floor]
    -- Apply KMS intertwining `E₀ * γ = γ * E'₀` and Hilbert–Schmidt Cauchy–Schwarz:
    have hkms : E₀ * γ = γ * E'₀ :=
      @dressedE_kms_intertwine _ _ _ hne_cfg _ _ _ hH hF_unit t μ₀ W
    let S_γ := CFC.sqrt γ
    have hγ_nn : (0 : Matrix _ _ ℂ) ≤ γ := hγ_psd.nonneg
    have hS_herm : S_γ.IsHermitian := (CFC.sqrt_nonneg γ).posSemidef.isHermitian
    have hSS : S_γ * S_γ = γ := CFC.sqrt_mul_sqrt_self γ hγ_nn
    have htr_cs : (E₀ * γ * E₀ᴴ * P).trace = ((S_γ * P)ᴴ * (S_γ * (E'₀ * E₀ᴴ))).trace := by
      calc (E₀ * γ * E₀ᴴ * P).trace
          = (γ * E'₀ * E₀ᴴ * P).trace := by rw [hkms]
        _ = (P * ((S_γ * S_γ) * (E'₀ * E₀ᴴ))).trace := by
            rw [hSS]
            calc (γ * E'₀ * E₀ᴴ * P).trace
                = ((γ * (E'₀ * E₀ᴴ)) * P).trace := by simp only [Matrix.mul_assoc]
              _ = (P * (γ * (E'₀ * E₀ᴴ))).trace := trace_mul_comm _ _
        _ = ((Pᴴ * S_γᴴ) * (S_γ * (E'₀ * E₀ᴴ))).trace := by
            rw [hP_herm.eq, hS_herm.eq]; simp only [Matrix.mul_assoc]
        _ = ((S_γ * P)ᴴ * (S_γ * (E'₀ * E₀ᴴ))).trace := by rw [conjTranspose_mul]
    have hcs := cauchy_schwarz_hs_trace (S_γ * P) (S_γ * (E'₀ * E₀ᴴ))
    have hSP_sq : (hsNorm (S_γ * P)) ^ 2 = (γ * P).trace.re := by
      rw [hsNorm_sq]
      have h1 : ((S_γ * P)ᴴ * (S_γ * P)).trace = (γ * P).trace := by
        calc ((S_γ * P)ᴴ * (S_γ * P)).trace
            = (P * (S_γ * S_γ) * P).trace := by
              rw [conjTranspose_mul, hP_herm.eq, hS_herm.eq]; simp only [Matrix.mul_assoc]
          _ = (γ * (P * P)).trace := by rw [hSS, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
          _ = (γ * P).trace := by rw [hP_idem]
      rw [h1]
    have hSM_le : hsNorm (S_γ * (E'₀ * E₀ᴴ)) ≤ C_E'2 * C_E2 + 1 := by
      let M := E'₀ * E₀ᴴ
      have hM_norm : opNorm M ≤ C_E'2 * C_E2 := by
        unfold opNorm at hE'₀_norm hE₀_norm ⊢
        calc ‖E'₀ * E₀ᴴ‖ ≤ ‖E'₀‖ * ‖E₀ᴴ‖ := norm_mul_le _ _
          _ = ‖E'₀‖ * ‖E₀‖ := by rw [Matrix.l2_opNorm_conjTranspose]
          _ ≤ C_E'2 * C_E2 :=
              mul_le_mul hE'₀_norm hE₀_norm (norm_nonneg _) hCE'2_pos.le
      have hsq : (hsNorm (S_γ * M)) ^ 2 ≤ (C_E'2 * C_E2 + 1) ^ 2 := by
        rw [hsNorm_sq]
        have h1 : ((S_γ * M)ᴴ * (S_γ * M)).trace = (γ * (M * Mᴴ)).trace := by
          calc ((S_γ * M)ᴴ * (S_γ * M)).trace
              = (Mᴴ * (S_γ * S_γ) * M).trace := by
                rw [conjTranspose_mul, hS_herm.eq]; simp only [Matrix.mul_assoc]
            _ = (γ * (M * Mᴴ)).trace := by rw [hSS, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
        rw [h1]
        have hMM_h : (M * Mᴴ).IsHermitian := by simpa using isHermitian_conjTranspose_mul_self Mᴴ
        have hbd := (le_abs_self _).trans (abs_trace_psd_mul_herm_le hγ_psd hMM_h)
        rw [hγ_tr1, mul_one] at hbd
        have hMM_norm : opNorm (M * Mᴴ) ≤ (C_E'2 * C_E2) ^ 2 := by
          unfold opNorm at hM_norm ⊢
          calc ‖M * Mᴴ‖ ≤ ‖M‖ * ‖Mᴴ‖ := norm_mul_le _ _
            _ = ‖M‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
            _ ≤ (C_E'2 * C_E2) ^ 2 := pow_le_pow_left₀ (norm_nonneg M) hM_norm 2
        refine (hbd.trans hMM_norm).trans ?_
        nlinarith [mul_pos hCE'2_pos hCE2_pos]
      exact (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp hsq
    have hineq : c_ball0 / 2 ≤ hsNorm (S_γ * P) * (C_E'2 * C_E2 + 1) := by
      calc c_ball0 / 2 ≤ (E₀ * γ * E₀ᴴ * P).trace.re := hE₀_floor
        _ ≤ ‖(E₀ * γ * E₀ᴴ * P).trace‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ = ‖((S_γ * P)ᴴ * (S_γ * (E'₀ * E₀ᴴ))).trace‖ := by rw [htr_cs]
        _ ≤ hsNorm (S_γ * P) * hsNorm (S_γ * (E'₀ * E₀ᴴ)) := hcs
        _ ≤ hsNorm (S_γ * P) * (C_E'2 * C_E2 + 1) :=
            mul_le_mul_of_nonneg_left hSM_le (hsNorm_nonneg _)
    have hdiv : c_ball0 / (2 * (C_E'2 * C_E2 + 1)) ≤ hsNorm (S_γ * P) := by
      have hden : 0 < C_E'2 * C_E2 + 1 := by positivity
      rw [div_mul_eq_div_div, div_le_iff₀ hden]
      exact hineq
    have hsq_le := pow_le_pow_left₀ (by positivity) hdiv 2
    rwa [hSP_sq] at hsq_le
  exact eig_floor_of_rank1_floor hO_loc hrank1_floor

/-! ### Block 4: Single-site Weyl–Heisenberg twirling and commutator lower bound (Step 3) -/

private def siteEmbed {D d : ℕ} {Λ : Finset (Site D)} (x : {x : Site D // x ∈ Λ})
    (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Config Λ d) (Config Λ d) ℂ :=
  fun p q =>
    if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = q y then M (p x) (q x) else 0

private lemma sum_ite_off_site {D d : ℕ} {Λ : Finset (Site D)} (x : {x : Site D // x ∈ Λ})
    (p : Config Λ d) (g : Config Λ d → ℂ) :
    (∑ q : Config Λ d, if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = q y then g q else 0) =
      ∑ a : Fin d, g (Function.update p x a) := by
  classical
  have hinj : Set.InjOn (Function.update p x) (Finset.univ : Finset (Fin d)) := by
    intro a₁ _ a₂ _ h
    have hx := congrFun h x
    simpa [Function.update] using hx
  rw [← Finset.sum_image hinj]
  have hsub : Finset.univ.image (Function.update p x) ⊆ (Finset.univ : Finset (Config Λ d)) :=
    Finset.subset_univ _
  symm
  trans ∑ q ∈ Finset.univ.image (Function.update p x),
      (if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = q y then g q else 0)
  · refine Finset.sum_congr rfl fun q hq => ?_
    rcases Finset.mem_image.mp hq with ⟨a, _, rfl⟩
    have hoff : ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = Function.update p x a y := by
      intro y hy; simp [Function.update, hy]
    rw [ite_true hoff]
  · refine Finset.sum_subset hsub fun q _ hq => ?_
    have hnot : ¬ ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = q y := by
      intro hall
      apply hq
      refine Finset.mem_image.mpr ⟨q x, Finset.mem_univ _, ?_⟩
      funext y
      by_cases hy : y = x
      · subst hy; simp [Function.update]
      · simp [Function.update, hy, hall y hy]
    rw [ite_false hnot]

private lemma siteEmbed_one {D d : ℕ} {Λ : Finset (Site D)} (x : {x : Site D // x ∈ Λ}) :
    siteEmbed x (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext p q
  unfold siteEmbed
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [one_apply_ne hpq]
    split_ifs with h
    · have hne_x : p x ≠ q x := fun hx => hpq (funext fun y => by
        by_cases hy : y = x
        · subst hy; exact hx
        · exact h y hy)
      exact one_apply_ne hne_x
    · rfl

private lemma siteEmbed_conjTranspose {D d : ℕ} {Λ : Finset (Site D)}
    (x : {x : Site D // x ∈ Λ}) (M : Matrix (Fin d) (Fin d) ℂ) :
    (siteEmbed x M)ᴴ = siteEmbed x Mᴴ := by
  ext p q
  simp only [conjTranspose_apply, siteEmbed]
  have hiff : (∀ y : {y : Site D // y ∈ Λ}, y ≠ x → q y = p y) ↔
      (∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = q y) :=
    ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
  by_cases h : ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = q y
  · rw [ite_true (hiff.mpr h), ite_true h]
  · rw [ite_false (mt hiff.mp h), ite_false h, star_zero]

private lemma siteEmbed_mul {D d : ℕ} {Λ : Finset (Site D)}
    (x : {x : Site D // x ∈ Λ}) (M₁ M₂ : Matrix (Fin d) (Fin d) ℂ) :
    siteEmbed x M₁ * siteEmbed x M₂ = siteEmbed x (M₁ * M₂) := by
  ext p q
  simp only [Matrix.mul_apply, siteEmbed]
  have hrew : (∑ r : Config Λ d,
      (if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = r y then M₁ (p x) (r x) else 0) *
      (if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → r y = q y then M₂ (r x) (q x) else 0)) =
      ∑ r : Config Λ d,
        if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = r y then
          M₁ (p x) (r x) *
            (if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → r y = q y then M₂ (r x) (q x) else 0)
        else 0 :=
    Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [hrew, sum_ite_off_site x p]
  by_cases hpq : ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = q y
  · rw [ite_true hpq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hupd : ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → Function.update p x a y = q y := by
      intro y hy; simp [Function.update, hy, hpq y hy]
    rw [ite_true hupd]; simp [Function.update]
  · rw [ite_false hpq]
    apply Finset.sum_eq_zero; intro a _
    have hnot : ¬ ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → Function.update p x a y = q y := by
      intro hall; apply hpq; intro y hy
      have := hall y hy; simpa [Function.update, hy] using this
    rw [ite_false hnot, mul_zero]

private lemma supportedOn_siteEmbed {D d : ℕ} {Λ : Finset (Site D)}
    (x : {x : Site D // x ∈ Λ}) (M : Matrix (Fin d) (Fin d) ℂ) :
    SupportedOn {x.1} (siteEmbed x M) := by
  have hx_mem : x.1 ∈ ({x.1} : Finset (Site D)) ∩ Λ :=
    Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, x.2⟩
  refine ⟨fun p₀ q₀ => M (p₀ ⟨x.1, hx_mem⟩) (q₀ ⟨x.1, hx_mem⟩), fun p q => ?_⟩
  unfold siteEmbed
  have hiff : (∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = q y) ↔
      (∀ y : {y : Site D // y ∈ Λ}, y.1 ∉ ({x.1} : Finset (Site D)) → p y = q y) := by
    simp only [Finset.mem_singleton]
    exact ⟨fun h y hy => h y (fun hxy => hy (congrArg Subtype.val hxy)),
      fun h y hy => h y (fun hxy => hy (Subtype.ext hxy))⟩
  by_cases h : ∀ y : {y : Site D // y ∈ Λ}, y.1 ∉ ({x.1} : Finset (Site D)) → p y = q y
  · rw [ite_true (hiff.mpr h), ite_true h]
  · rw [ite_false (mt hiff.mp h), ite_false h]

private lemma site_weyl_twirl {D d : ℕ} {Λ : Finset (Site D)} (hd0 : 0 < d)
    (x : {x : Site D // x ∈ Λ}) (Y : Matrix (Config Λ d) (Config Λ d) ℂ) :
    ∑ k : Fin d × Fin d,
      (siteEmbed x (weylUnitary hd0 k))ᴴ * Y * (siteEmbed x (weylUnitary hd0 k)) =
      ((d : ℂ) ^ 2) • condExp (Λ \ {x.1}) Y := by
  have hsdiff_compl : Λ \ (Λ \ {x.1}) = {x.1} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨hzΛ, hn⟩ => by by_contra hne; exact hn ⟨hzΛ, hne⟩,
      fun h => by subst h; exact ⟨x.2, fun h' => h'.2 rfl⟩⟩
  have hcard1 : (Λ \ (Λ \ {x.1})).card = 1 := by rw [hsdiff_compl, Finset.card_singleton]
  ext p q
  rw [Matrix.sum_apply]
  have hterm : ∀ k : Fin d × Fin d,
      ((siteEmbed x (weylUnitary hd0 k))ᴴ * Y * (siteEmbed x (weylUnitary hd0 k))) p q =
        ∑ a : Fin d, ∑ b : Fin d,
          Y (Function.update p x a) (Function.update q x b) *
            ((weylUnitary hd0 k)ᴴ *
              (Matrix.of fun i j : Fin d => if i = a ∧ j = b then (1 : ℂ) else 0) *
              (weylUnitary hd0 k)) (p x) (q x) := by
    intro k
    let W := weylUnitary hd0 k
    conv_lhs =>
      rw [siteEmbed_conjTranspose, Matrix.mul_assoc]
      simp only [Matrix.mul_apply, siteEmbed]
    have h1 : (∑ r₁ : Config Λ d,
        (if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = r₁ y then Wᴴ (p x) (r₁ x) else 0) *
        (∑ r₂ : Config Λ d, Y r₁ r₂ *
          (if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → r₂ y = q y then W (r₂ x) (q x) else 0))) =
        ∑ r₁ : Config Λ d,
          if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → p y = r₁ y then
            Wᴴ (p x) (r₁ x) *
              (∑ r₂ : Config Λ d,
                if ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → q y = r₂ y then
                  Y r₁ r₂ * W (r₂ x) (q x)
                else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      split_ifs
      · congr 1
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        have hiff : (∀ y : {y : Site D // y ∈ Λ}, y ≠ x → r₂ y = q y) ↔
            (∀ y : {y : Site D // y ∈ Λ}, y ≠ x → q y = r₂ y) :=
          ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
        by_cases h2 : ∀ y : {y : Site D // y ∈ Λ}, y ≠ x → q y = r₂ y
        · rw [ite_true (hiff.mpr h2), ite_true h2]
        · rw [ite_false (mt hiff.mp h2), ite_false h2, mul_zero]
      · ring
    rw [h1, sum_ite_off_site x p]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_ite_off_site x q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have helem : ((Wᴴ * (Matrix.of fun i j : Fin d => if i = a ∧ j = b then (1 : ℂ) else 0) * W)
        (p x) (q x)) = Wᴴ (p x) a * W b (q x) := by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hi; simp [hi]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · intro j _ hj
        have h0 : ∑ i : Fin d, Wᴴ (p x) i * (if i = a ∧ j = b then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hj]
        rw [h0, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    dsimp only [W] at helem ⊢
    rw [helem]
    simp only [Function.update_self]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  trans ∑ a : Fin d, ∑ b : Fin d,
      Y (Function.update p x a) (Function.update q x b) *
        (∑ k : Fin d × Fin d,
          ((weylUnitary hd0 k)ᴴ *
            (Matrix.of fun i j : Fin d => if i = a ∧ j = b then (1 : ℂ) else 0) *
            (weylUnitary hd0 k)) (p x) (q x))
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  · have htw_ab : ∀ a b : Fin d,
        (∑ k : Fin d × Fin d,
          ((weylUnitary hd0 k)ᴴ *
            (Matrix.of fun i j : Fin d => if i = a ∧ j = b then (1 : ℂ) else 0) *
            (weylUnitary hd0 k)) (p x) (q x)) =
          if a = b ∧ p x = q x then (d : ℂ) else 0 := by
      intro a b
      let E_ab : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.of fun i j => if i = a ∧ j = b then 1 else 0
      have htw := congrFun (congrFun (weylUnitary_twirl hd0 E_ab) (p x)) (q x)
      rw [Matrix.sum_apply] at htw
      change (∑ k : Fin d × Fin d, ((weylUnitary hd0 k)ᴴ * E_ab * (weylUnitary hd0 k)) (p x) (q x)) = _
      rw [htw]
      have htr_E : E_ab.trace = if a = b then 1 else 0 := by
        simp only [Matrix.trace, diag_apply, E_ab, Matrix.of_apply]
        by_cases hab : a = b
        · subst hab
          rw [ite_true rfl, Finset.sum_eq_single a]
          · simp
          · intro i _ hi; simp [hi]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · rw [ite_false hab]
          apply Finset.sum_eq_zero; intro i _; split_ifs with h
          · exact absurd (h.1.symm.trans h.2) hab
          · rfl
      rw [htr_E]
      by_cases hab : a = b <;> by_cases hpx : p x = q x <;> simp [hab, hpx]
    simp_rw [htw_ab]
    -- Compare with `((d : ℂ) ^ 2) • condExp (Λ \ {x.1}) Y p q`!
    simp only [Matrix.smul_apply, condExp, smul_eq_mul]
    have hcond_iff : (∀ y : {y : Site D // y ∈ Λ}, y.1 ∉ Λ \ {x.1} → p y = q y) ↔ p x = q x := by
      constructor
      · intro h; exact h x (fun hx => (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton_self _))
      · intro hpx y hy
        have hyx : y = x := by
          apply Subtype.ext
          by_contra hne
          exact hy (Finset.mem_sdiff.mpr ⟨y.2, Finset.notMem_singleton.mpr hne⟩)
        subst hyx; exact hpx
    by_cases hpx : p x = q x
    · rw [ite_true (hcond_iff.mpr hpx), hcard1, pow_one]
      have hsum_lhs : (∑ a : Fin d, ∑ b : Fin d,
          Y (Function.update p x a) (Function.update q x b) *
            (if a = b ∧ p x = q x then (d : ℂ) else 0)) =
          (d : ℂ) * ∑ a : Fin d, Y (Function.update p x a) (Function.update q x a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [ite_true ⟨rfl, hpx⟩, mul_comm]
        · intro b _ hb; rw [ite_false (fun h => hb h.1.symm), mul_zero]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hsum_lhs]
      let e_cfg : Config (Λ \ (Λ \ {x.1})) d ≃ Fin d :=
        { toFun := fun η => η ⟨x.1, by rw [hsdiff_compl]; exact Finset.mem_singleton_self _⟩
          invFun := fun a _ => a
          left_inv := fun η => by
            funext z
            have hmem : z.1 ∈ ({x.1} : Finset (Site D)) :=
              Eq.mp (congrArg (z.1 ∈ ·) hsdiff_compl) z.2
            have hzx : z.1 = x.1 := Finset.mem_singleton.mp hmem
            have hz : z = ⟨x.1, by rw [hsdiff_compl]; exact Finset.mem_singleton_self _⟩ :=
              Subtype.ext hzx
            rw [hz]
          right_inv := fun _ => rfl }
      have hsplice : ∀ (r : Config Λ d) (a : Fin d),
          spliceCfg (Λ \ {x.1}) r (e_cfg.symm a) = Function.update r x a := by
        intro r a; funext y; unfold spliceCfg
        by_cases hyx : y = x
        · subst hyx
          have hnot : y.1 ∉ Λ \ {y.1} := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)
          simp [hnot, e_cfg]
        · have hin : y.1 ∈ Λ \ {x.1} :=
            Finset.mem_sdiff.mpr ⟨y.2, Finset.notMem_singleton.mpr (Subtype.ext_iff.not.mp hyx)⟩
          simp [hin, Function.update, hyx]
      have hsum_rhs : ∑ η : Config (Λ \ (Λ \ {x.1})) d,
          Y (spliceCfg (Λ \ {x.1}) p η) (spliceCfg (Λ \ {x.1}) q η) =
          ∑ a : Fin d, Y (Function.update p x a) (Function.update q x a) := by
        rw [← Equiv.sum_comp e_cfg.symm]
        exact Finset.sum_congr rfl fun a _ => by rw [hsplice p a, hsplice q a]
      rw [hsum_rhs]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
      field_simp
    · rw [ite_false (mt hcond_iff.mp hpx), mul_zero]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      rw [ite_false (fun h => hpx h.2), mul_zero]

private lemma condExp_compl_singleton_tensorString {D d : ℕ} {Λ : Finset (Site D)}
    (B : SiteBasis d) (x : {x : Site D // x ∈ Λ}) (s : StringIdx Λ d) :
    condExp (Λ \ {x.1}) (tensorString B s) =
      if x.1 ∈ stringSupp s then 0 else tensorString B s := by
  have hd2 := B.hd
  have hd0 : 0 < d := by omega
  by_cases hx_in : x.1 ∈ stringSupp s
  · rw [ite_true hx_in]
    have hsx_ne : (s x).val ≠ 0 := by
      rcases Finset.mem_image.mp hx_in with ⟨x', hx'_f, hval⟩
      have hxx' : x' = x := Subtype.ext hval
      subst hxx'
      exact (Finset.mem_filter.mp hx'_f).2
    have hsx_ne0 : s x ≠ ⟨0, by nlinarith⟩ := fun h => hsx_ne (congrArg Fin.val h)
    have htr0 : (B.elem (s x)).trace = 0 := by
      have h1 : B.elem (s x) = B.elem (s x) * B.elem ⟨0, by nlinarith⟩ := by
        rw [B.elem_zero, Matrix.mul_one]
      rw [h1, B.orthonormal, ite_false hsx_ne0]
    have hsdiff_compl : Λ \ (Λ \ {x.1}) = {x.1} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun ⟨hzΛ, hn⟩ => by by_contra hne; exact hn ⟨hzΛ, hne⟩,
        fun h => by subst h; exact ⟨x.2, fun h' => h'.2 rfl⟩⟩
    ext p q
    unfold condExp
    split_ifs with h
    · simp only [Matrix.zero_apply]
      suffices hsum0 : ∑ η : Config (Λ \ (Λ \ {x.1})) d,
          tensorString B s (spliceCfg (Λ \ {x.1}) p η) (spliceCfg (Λ \ {x.1}) q η) = 0 by
        rw [hsum0, mul_zero]
      let e_cfg : Config (Λ \ (Λ \ {x.1})) d ≃ Fin d :=
        { toFun := fun η => η ⟨x.1, by rw [hsdiff_compl]; exact Finset.mem_singleton_self _⟩
          invFun := fun a _ => a
          left_inv := fun η => by
            funext z
            have hmem : z.1 ∈ ({x.1} : Finset (Site D)) :=
              Eq.mp (congrArg (z.1 ∈ ·) hsdiff_compl) z.2
            have hzx : z.1 = x.1 := Finset.mem_singleton.mp hmem
            have hz : z = ⟨x.1, by rw [hsdiff_compl]; exact Finset.mem_singleton_self _⟩ :=
              Subtype.ext hzx
            rw [hz]
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e_cfg.symm]
      have hprod_split : ∀ a : Fin d,
          tensorString B s (spliceCfg (Λ \ {x.1}) p (e_cfg.symm a))
            (spliceCfg (Λ \ {x.1}) q (e_cfg.symm a)) =
          B.elem (s x) a a *
            ∏ y ∈ Finset.univ.erase x, B.elem (s y) (p y) (q y) := by
        intro a
        unfold tensorString
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
        congr 1
        · have hnot : x.1 ∉ Λ \ {x.1} :=
            fun hx => (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton_self _)
          simp [spliceCfg, hnot, e_cfg]
        · refine Finset.prod_congr rfl fun y hy => ?_
          have hyx : y ≠ x := Finset.ne_of_mem_erase hy
          have hin : y.1 ∈ Λ \ {x.1} :=
            Finset.mem_sdiff.mpr ⟨y.2, Finset.notMem_singleton.mpr (Subtype.ext_iff.not.mp hyx)⟩
          simp [spliceCfg, hin]
      simp_rw [hprod_split, ← Finset.sum_mul]
      have htr_eq : (∑ a : Fin d, B.elem (s x) a a) = (B.elem (s x)).trace := rfl
      rw [htr_eq, htr0, zero_mul]
    · rfl
  · rw [ite_false hx_in]
    have hsub : stringSupp s ⊆ Λ \ {x.1} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨y', _, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨y'.2, Finset.notMem_singleton.mpr ?_⟩
      intro heq
      rw [heq] at hy
      exact hx_in hy
    exact condExp_eq_self_of_supportedOn hd0
      (SupportedOn.mono hsub (supportedOn_tensorString B s))

private lemma armFieldIdx_idx_injective {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) :
    Function.Injective (fun q : ArmFieldIdx A => (A.arm q.1).idx q.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only at heq
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases (A.arm i₁).idx_nonid j₁ with ⟨z, hz⟩
    have hz1 : z ∈ geom.Uplus i₁ :=
      geom.U_sub_plus i₁ (geom.K_sub i₁ (A.arm_supp i₁ j₁ hz))
    have hz2 : z ∈ geom.Uplus i₂ := by
      rw [heq] at hz
      exact geom.U_sub_plus i₂ (geom.K_sub i₂ (A.arm_supp i₂ j₂ hz))
    exact Finset.disjoint_left.mp (geom.Uplus_disj hne) hz1 hz2
  subst hi
  exact Sigma.ext rfl (heq_of_eq ((A.arm i₁).idx_inj heq))

private theorem lem_8_3_weyl_comm_floor
    {D d p R_A L_max : ℕ} {J_A : ℝ} (hd : 2 ≤ d)
    {Λ : Finset (Site D)} {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A)
    {γ : Matrix (Config Λ d) (Config Λ d) ℂ} (hγ_psd : γ.PosSemidef)
    {c_eig : ℝ} (hc_eig_nn : 0 ≤ c_eig)
    (heig : ∀ (x : Site D),
      let S := Λ.filter fun y => siteDist y x ≤ 2 * R_A
      ∀ (O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ),
        O_loc.IsHermitian →
        c_eig * (O_loc * O_loc).trace.re ≤
          (γ * (embedLocal S O_loc * embedLocal S O_loc)).trace.re) :
    have hd0 : 0 < d := by omega
    c_eig * A.normV ≤
      (1 / (d : ℝ) ^ 2) *
        ∑ x : {x : Site D // x ∈ Λ}, ∑ k : Fin d × Fin d,
          (γ * ((A.toMatrix * siteEmbed x (weylUnitary hd0 k) -
              siteEmbed x (weylUnitary hd0 k) * A.toMatrix)ᴴ *
            (A.toMatrix * siteEmbed x (weylUnitary hd0 k) -
              siteEmbed x (weylUnitary hd0 k) * A.toMatrix))).trace.re := by
  have hd0 : 0 < d := by omega
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hA_herm : A.toMatrix.IsHermitian := armCanonicalField_isHermitian A
  -- Pointwise lower bound at each `x : {x : Site D // x ∈ Λ}`:
  have hsite_floor : ∀ x : {x : Site D // x ∈ Λ},
      c_eig * (∑ q ∈ Finset.univ.filter
          (fun q : ArmFieldIdx A => x.1 ∈ stringSupp ((A.arm q.1).idx q.2)),
          (A.totWeight q) ^ 2) ≤
        (1 / (d : ℝ) ^ 2) * ∑ k : Fin d × Fin d,
          (γ * ((A.toMatrix * siteEmbed x (weylUnitary hd0 k) -
              siteEmbed x (weylUnitary hd0 k) * A.toMatrix)ᴴ *
            (A.toMatrix * siteEmbed x (weylUnitary hd0 k) -
              siteEmbed x (weylUnitary hd0 k) * A.toMatrix))).trace.re := by
    intro x
    let projA := condExp (Λ \ {x.1}) A.toMatrix
    let Δ := A.toMatrix - projA
    have hΔ_herm : Δ.IsHermitian := by
      change Δᴴ = Δ; dsimp only [Δ, projA]
      rw [conjTranspose_sub, hA_herm.eq, (condExp_isHermitian _ hA_herm).eq]
    have hprojΔ : condExp (Λ \ {x.1}) Δ = 0 := by
      dsimp only [Δ, projA]
      rw [condExp_sub,
        condExp_eq_self_of_supportedOn hd0 (supportedOn_condExp (Λ \ {x.1}) A.toMatrix),
        sub_self]
    -- `[A, U_k] = [Δ, U_k]` since `projA` is supported on `Λ \ {x.1}` disjoint from `{x.1}`:
    have hcomm_Δ : ∀ k : Fin d × Fin d,
        A.toMatrix * siteEmbed x (weylUnitary hd0 k) -
          siteEmbed x (weylUnitary hd0 k) * A.toMatrix =
        Δ * siteEmbed x (weylUnitary hd0 k) -
          siteEmbed x (weylUnitary hd0 k) * Δ := by
      intro k
      have hdisj : Disjoint (Λ \ {x.1}) ({x.1} : Finset (Site D)) :=
        Finset.sdiff_disjoint
      have hc := SupportedOn.commute_of_disjoint (supportedOn_condExp (Λ \ {x.1}) A.toMatrix)
        (supportedOn_siteEmbed x (weylUnitary hd0 k)) hdisj
      dsimp only [Δ, projA]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      rw [hc]; abel
    simp_rw [hcomm_Δ]
    -- Average `[Δ, U_k]ᴴ * [Δ, U_k]` over `k : Fin d × Fin d`:
    have htwirl_Δ : (1 / (d : ℝ) ^ 2) * ∑ k : Fin d × Fin d,
        (γ * ((Δ * siteEmbed x (weylUnitary hd0 k) -
            siteEmbed x (weylUnitary hd0 k) * Δ)ᴴ *
          (Δ * siteEmbed x (weylUnitary hd0 k) -
            siteEmbed x (weylUnitary hd0 k) * Δ))).trace.re ≥
        (γ * (Δ * Δ)).trace.re := by
      have hexp_k : ∀ k : Fin d × Fin d,
          let U_k := siteEmbed x (weylUnitary hd0 k)
          (Δ * U_k - U_k * Δ)ᴴ * (Δ * U_k - U_k * Δ) =
            (Δ * U_k)ᴴ * (Δ * U_k) + Δ * Δ -
              ((U_kᴴ * Δ * U_k) * Δ + Δ * (U_kᴴ * Δ * U_k)) := by
        intro k U_k
        have hUstarU : U_kᴴ * U_k = 1 := by
          dsimp only [U_k]
          rw [siteEmbed_conjTranspose, siteEmbed_mul,
            weylUnitary_conjTranspose_mul_self hd0 k, siteEmbed_one]
        calc (Δ * U_k - U_k * Δ)ᴴ * (Δ * U_k - U_k * Δ)
            = (U_kᴴ * Δᴴ - Δᴴ * U_kᴴ) * (Δ * U_k - U_k * Δ) := by
              rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
          _ = (Δ * U_k)ᴴ * (Δ * U_k) + Δ * (U_kᴴ * U_k) * Δ -
                ((U_kᴴ * Δ * U_k) * Δ + Δ * (U_kᴴ * Δ * U_k)) := by
              rw [conjTranspose_mul, hΔ_herm.eq]
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
              abel
          _ = _ := by rw [hUstarU, Matrix.mul_one]
      have hsum_mat : ∑ k : Fin d × Fin d,
          (Δ * siteEmbed x (weylUnitary hd0 k) -
            siteEmbed x (weylUnitary hd0 k) * Δ)ᴴ *
          (Δ * siteEmbed x (weylUnitary hd0 k) -
            siteEmbed x (weylUnitary hd0 k) * Δ) =
          (∑ k : Fin d × Fin d,
            (Δ * siteEmbed x (weylUnitary hd0 k))ᴴ * (Δ * siteEmbed x (weylUnitary hd0 k))) +
          ((d : ℂ) ^ 2) • (Δ * Δ) := by
        simp_rw [hexp_k]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hcross0 : ∑ k : Fin d × Fin d,
            (((siteEmbed x (weylUnitary hd0 k))ᴴ * Δ * siteEmbed x (weylUnitary hd0 k)) * Δ +
              Δ * ((siteEmbed x (weylUnitary hd0 k))ᴴ * Δ * siteEmbed x (weylUnitary hd0 k))) = 0 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            site_weyl_twirl hd0 x Δ, hprojΔ, smul_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
        rw [hcross0, sub_zero]
        congr 1
        ext i j
        simp [Matrix.sum_apply, sq]
      have hre_sum : ∑ k : Fin d × Fin d,
          (γ * ((Δ * siteEmbed x (weylUnitary hd0 k) -
              siteEmbed x (weylUnitary hd0 k) * Δ)ᴴ *
            (Δ * siteEmbed x (weylUnitary hd0 k) -
              siteEmbed x (weylUnitary hd0 k) * Δ))).trace.re =
          (∑ k : Fin d × Fin d,
            (γ * ((Δ * siteEmbed x (weylUnitary hd0 k))ᴴ *
              (Δ * siteEmbed x (weylUnitary hd0 k)))).trace.re) +
          ((d : ℝ) ^ 2) * (γ * (Δ * Δ)).trace.re := by
        rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, hsum_mat,
          Matrix.mul_add, trace_add, Complex.add_re,
          Finset.mul_sum, trace_sum, Complex.re_sum,
          Matrix.mul_smul, trace_smul, smul_eq_mul]
        have hcast : ((d : ℂ) ^ 2) = (((d : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.re_ofReal_mul]
      rw [hre_sum]
      have hpsd_sum : 0 ≤ ∑ k : Fin d × Fin d,
          (γ * ((Δ * siteEmbed x (weylUnitary hd0 k))ᴴ *
            (Δ * siteEmbed x (weylUnitary hd0 k)))).trace.re :=
        Finset.sum_nonneg fun k _ =>
          p1_tr_prod_nonneg hγ_psd (posSemidef_conjTranspose_mul_self _)
      have hd_ne : (d : ℝ) ^ 2 ≠ 0 := by positivity
      calc (γ * (Δ * Δ)).trace.re
          = (1 / (d : ℝ) ^ 2) * (0 + ((d : ℝ) ^ 2) * (γ * (Δ * Δ)).trace.re) := by
            field_simp; ring
        _ ≤ (1 / (d : ℝ) ^ 2) *
              ((∑ k : Fin d × Fin d,
                (γ * ((Δ * siteEmbed x (weylUnitary hd0 k))ᴴ *
                  (Δ * siteEmbed x (weylUnitary hd0 k)))).trace.re) +
                ((d : ℝ) ^ 2) * (γ * (Δ * Δ)).trace.re) :=
            mul_le_mul_of_nonneg_left (add_le_add_left hpsd_sum _) (by positivity)
    -- Express `Δ = embedLocal S_x O_loc` on `S_x = B_Λ(x.1, 2 * R_A)`:
    let S_x := Λ.filter fun y => siteDist y x.1 ≤ 2 * R_A
    let Q_x := Finset.univ.filter fun q : ArmFieldIdx A => x.1 ∈ stringSupp ((A.arm q.1).idx q.2)
    have hsupp_Qx : ∀ q ∈ Q_x, stringSupp ((A.arm q.1).idx q.2) ⊆ S_x := by
      intro q hq y hy
      have hx_in : x.1 ∈ stringSupp ((A.arm q.1).idx q.2) := (Finset.mem_filter.mp hq).2
      rcases Finset.mem_image.mp hy with ⟨y', _, rfl⟩
      refine Finset.mem_filter.mpr ⟨y'.2, ?_⟩
      have h1 : siteDist y'.1 ((A.arm q.1).center q.2) ≤ R_A :=
        ((A.arm q.1).range_bound q.2 y'.1 hy).trans (A.arm_range q.1)
      have h2 : siteDist x.1 ((A.arm q.1).center q.2) ≤ R_A :=
        ((A.arm q.1).range_bound q.2 x.1 hx_in).trans (A.arm_range q.1)
      have htri := siteDist_triangle y'.1 ((A.arm q.1).center q.2) x.1
      rw [siteDist_symm ((A.arm q.1).center q.2) x.1] at htri
      omega
    let O_loc : Matrix (Config (S_x ∩ Λ) d) (Config (S_x ∩ Λ) d) ℂ :=
      ∑ q ∈ Q_x, (((A.arm q.1).coeff q.2 : ℝ) : ℂ) •
        localStringMatrix B S_x ((A.arm q.1).idx q.2)
    have hO_loc_herm : O_loc.IsHermitian := by
      change O_locᴴ = O_loc
      dsimp only [O_loc]
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      congr 1
      ext p₀ q₀
      simp only [conjTranspose_apply, localStringMatrix, star_prod]
      refine Finset.prod_congr rfl fun y _ => ?_
      exact congrFun
        (congrFun (B.elem_herm (((A.arm q.1).idx q.2) ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)).eq
          (p₀ y))
        (q₀ y)
    have hΔ_eq : Δ = embedLocal S_x O_loc := by
      have hΔ_sum : Δ = ∑ q ∈ Q_x,
          (((A.arm q.1).coeff q.2 : ℝ) : ℂ) • tensorString B ((A.arm q.1).idx q.2) := by
        dsimp only [Δ, projA]
        unfold ArmCanonicalField.toMatrix CanonicalField.toMatrix
        rw [condExp_sum, ← Finset.sum_sub_distrib]
        have harm_sub : ∀ i : Fin p,
            (((A.arm i).scalar : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) +
              ∑ j : Fin (A.arm i).numStrings,
                ((A.arm i).coeff j : ℂ) • tensorString B ((A.arm i).idx j)) -
            condExp (Λ \ {x.1})
              (((A.arm i).scalar : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) +
                ∑ j : Fin (A.arm i).numStrings,
                  ((A.arm i).coeff j : ℂ) • tensorString B ((A.arm i).idx j)) =
            ∑ j : Fin (A.arm i).numStrings,
              if x.1 ∈ stringSupp ((A.arm i).idx j) then
                (((A.arm i).coeff j : ℝ) : ℂ) • tensorString B ((A.arm i).idx j)
              else 0 := by
          intro i
          rw [condExp_add, condExp_smul,
            condExp_eq_self_of_supportedOn hd0 (SupportedOn.one (Λ \ {x.1})),
            add_sub_add_left_eq_sub, condExp_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [condExp_smul, condExp_compl_singleton_tensorString B x ((A.arm i).idx j)]
          split_ifs <;> simp
        simp_rw [harm_sub]
        let f_q : ArmFieldIdx A → Matrix (Config Λ d) (Config Λ d) ℂ := fun q =>
          (((A.arm q.1).coeff q.2 : ℝ) : ℂ) • tensorString B ((A.arm q.1).idx q.2)
        have hsigma : (∑ i : Fin p, ∑ j : Fin (A.arm i).numStrings,
            if x.1 ∈ stringSupp ((A.arm i).idx j) then f_q ⟨i, j⟩ else 0) =
            ∑ q : ArmFieldIdx A,
              if x.1 ∈ stringSupp ((A.arm q.1).idx q.2) then f_q q else 0 :=
          (Finset.sum_sigma Finset.univ (fun i : Fin p => (Finset.univ : Finset (Fin (A.arm i).numStrings)))
            (fun q : ArmFieldIdx A =>
              if x.1 ∈ stringSupp ((A.arm q.1).idx q.2) then f_q q else 0)).symm
        change (∑ i : Fin p, ∑ j : Fin (A.arm i).numStrings,
          if x.1 ∈ stringSupp ((A.arm i).idx j) then f_q ⟨i, j⟩ else 0) =
          ∑ q ∈ Q_x, f_q q
        rw [hsigma, ← Finset.sum_filter]
      rw [hΔ_sum]
      have hemb_sum : ∀ (s : Finset (ArmFieldIdx A)), (∀ q ∈ s, q ∈ Q_x) →
          ∑ q ∈ s, (((A.arm q.1).coeff q.2 : ℝ) : ℂ) • tensorString B ((A.arm q.1).idx q.2) =
            embedLocal S_x (∑ q ∈ s, (((A.arm q.1).coeff q.2 : ℝ) : ℂ) •
              localStringMatrix B S_x ((A.arm q.1).idx q.2)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => intro _; ext p q; simp [embedLocal]
        | insert q₀ s hq₀ ih =>
          intro hmem
          rw [Finset.sum_insert hq₀, Finset.sum_insert hq₀,
            ih (fun q hq => hmem q (Finset.mem_insert_of_mem hq)),
            tensorString_eq_embedLocal B (hsupp_Qx q₀ (hmem q₀ (Finset.mem_insert_self _ _)))]
          ext p q; simp only [embedLocal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          split_ifs <;> ring
      exact hemb_sum Q_x (fun _ h => h)
    -- Compute `(O_loc * O_loc).trace.re`:
    have hOO_tr_ge : ∑ q ∈ Q_x, (A.totWeight q) ^ 2 ≤ (O_loc * O_loc).trace.re := by
      have hinj := armFieldIdx_idx_injective A
      have hOO_tr : (O_loc * O_loc).trace =
          ((d : ℂ) ^ (S_x ∩ Λ).card) *
            ∑ q ∈ Q_x, ((((A.arm q.1).coeff q.2 ^ 2 : ℝ) : ℂ)) := by
        dsimp only [O_loc]
        rw [Finset.sum_mul, trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
        rw [Finset.mul_sum, trace_sum, Finset.sum_eq_single q₁]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
            trace_localStringMatrix_mul B S_x (hsupp_Qx q₁ hq₁) (hsupp_Qx q₁ hq₁),
            ite_true rfl, smul_eq_mul]
          push_cast; ring
        · intro q₂ hq₂ hne
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
            trace_localStringMatrix_mul B S_x (hsupp_Qx q₁ hq₁) (hsupp_Qx q₂ hq₂),
            ite_false (fun h => hne (hinj h).symm), smul_zero]
        · intro habs; exact absurd hq₁ habs
      have hre : (O_loc * O_loc).trace.re =
          ((d : ℝ) ^ (S_x ∩ Λ).card) * ∑ q ∈ Q_x, (A.totWeight q) ^ 2 := by
        have hcast : ((d : ℂ) ^ (S_x ∩ Λ).card) *
            (∑ q ∈ Q_x, ((((A.arm q.1).coeff q.2 ^ 2 : ℝ) : ℂ))) =
            ((((d : ℝ) ^ (S_x ∩ Λ).card * ∑ q ∈ Q_x, (A.totWeight q) ^ 2 : ℝ) : ℂ)) := by
          unfold ArmCanonicalField.totWeight
          simp only [sq_abs]
          push_cast; rfl
        rw [hOO_tr, hcast, Complex.ofReal_re]
      rw [hre]
      have hpow1 : (1 : ℝ) ≤ (d : ℝ) ^ (S_x ∩ Λ).card := one_le_pow₀ hd1R
      have hsum_nn : 0 ≤ ∑ q ∈ Q_x, (A.totWeight q) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have heig_x := heig x.1 O_loc hO_loc_herm
    rw [← hΔ_eq] at heig_x
    calc c_eig * ∑ q ∈ Q_x, (A.totWeight q) ^ 2
        ≤ c_eig * (O_loc * O_loc).trace.re := mul_le_mul_of_nonneg_left hOO_tr_ge hc_eig_nn
      _ ≤ (γ * (Δ * Δ)).trace.re := heig_x
      _ ≤ _ := htwirl_Δ
  -- Sum `hsite_floor x` over all `x : {x : Site D // x ∈ Λ}`:
  have hsum_sites : A.normV ≤
      ∑ x : {x : Site D // x ∈ Λ},
        ∑ q ∈ Finset.univ.filter
          (fun q : ArmFieldIdx A => x.1 ∈ stringSupp ((A.arm q.1).idx q.2)),
          (A.totWeight q) ^ 2 := by
    have hswap : (∑ x : {x : Site D // x ∈ Λ},
        ∑ q ∈ Finset.univ.filter
          (fun q : ArmFieldIdx A => x.1 ∈ stringSupp ((A.arm q.1).idx q.2)),
          (A.totWeight q) ^ 2) =
        ∑ q : ArmFieldIdx A,
          ((Finset.univ.filter
            (fun x : {x : Site D // x ∈ Λ} => x.1 ∈ stringSupp ((A.arm q.1).idx q.2))).card : ℝ) *
            (A.totWeight q) ^ 2 := by
      trans ∑ x : {x : Site D // x ∈ Λ}, ∑ q : ArmFieldIdx A,
          if x.1 ∈ stringSupp ((A.arm q.1).idx q.2) then (A.totWeight q) ^ 2 else 0
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, ← A.sum_totWeight_sq]
    refine Finset.sum_le_sum fun q _ => ?_
    rcases (A.arm q.1).idx_nonid q.2 with ⟨y, hy⟩
    rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
    have hcard_pos : 1 ≤ (Finset.univ.filter
        (fun x : {x : Site D // x ∈ Λ} => x.1 ∈ stringSupp ((A.arm q.1).idx q.2))).card :=
      Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    have hcard1 : (1 : ℝ) ≤ ((Finset.univ.filter
        (fun x : {x : Site D // x ∈ Λ} => x.1 ∈ stringSupp ((A.arm q.1).idx q.2))).card : ℝ) := by
      exact_mod_cast hcard_pos
    nlinarith [sq_nonneg (A.totWeight q)]
  calc c_eig * A.normV
      ≤ c_eig * ∑ x : {x : Site D // x ∈ Λ},
          ∑ q ∈ Finset.univ.filter
            (fun q : ArmFieldIdx A => x.1 ∈ stringSupp ((A.arm q.1).idx q.2)),
            (A.totWeight q) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_sites hc_eig_nn
    _ = ∑ x : {x : Site D // x ∈ Λ},
          c_eig * ∑ q ∈ Finset.univ.filter
            (fun q : ArmFieldIdx A => x.1 ∈ stringSupp ((A.arm q.1).idx q.2)),
            (A.totWeight q) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ x : {x : Site D // x ∈ Λ},
          (1 / (d : ℝ) ^ 2) * ∑ k : Fin d × Fin d,
            (γ * ((A.toMatrix * siteEmbed x (weylUnitary hd0 k) -
                siteEmbed x (weylUnitary hd0 k) * A.toMatrix)ᴴ *
              (A.toMatrix * siteEmbed x (weylUnitary hd0 k) -
                siteEmbed x (weylUnitary hd0 k) * A.toMatrix))).trace.re :=
        Finset.sum_le_sum fun x _ => hsite_floor x
    _ = _ := (Finset.mul_sum _ _ _).symm

/-! ### Block 5: Dressed replacement, `T` operator bounds, and `lem_8_3_variance_floor_proof` -/

private lemma sum_beta_sq_le {D d p R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) :
    let β : Site D → ℝ := fun y =>
      ∑ q : ArmFieldIdx A,
        A.totWeight q * Real.exp (-((1 / 2 : ℝ) * (siteDist (A.totCenter q) y : ℝ)))
    let M_mult : ℕ := max 1 (p * L_max)
    let L_14 : ℝ := ((1 + Real.exp (-(1 / 4 : ℝ))) / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ D
    ∑ x : {x : Site D // x ∈ Λ}, (β x.1) ^ 2 ≤
      (((M_mult : ℝ) + 1) * L_14 ^ 2) * A.normV := by
  intro β M_mult L_14
  have h1e4 : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hL14_nn : 0 ≤ L_14 := by dsimp only [L_14]; positivity
  have hAtot_mult : ∀ x : Site D,
      (Finset.univ.filter fun q : ArmFieldIdx A => A.totCenter q = x).card ≤ M_mult :=
    fun x => (mult_le_of_level_bound A.totLevel_bound x).trans (le_max_right 1 (p * L_max))
  have hpoint : ∀ y : Site D, (β y) ^ 2 ≤
      ∑ q₁ : ArmFieldIdx A, ∑ q₂ : ArmFieldIdx A,
        A.totWeight q₁ * A.totWeight q₂ *
          Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) (A.totCenter q₂) : ℝ))) *
          Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) y : ℝ))) := by
    intro y
    have hsq : (β y) ^ 2 = ∑ q₁ : ArmFieldIdx A, ∑ q₂ : ArmFieldIdx A,
        A.totWeight q₁ * A.totWeight q₂ *
          Real.exp (-((1 / 2 : ℝ) *
            ((siteDist (A.totCenter q₁) y : ℝ) + (siteDist (A.totCenter q₂) y : ℝ)))) := by
      dsimp only [β]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      have hexp : Real.exp (-((1 / 2 : ℝ) * (siteDist (A.totCenter q₁) y : ℝ))) *
          Real.exp (-((1 / 2 : ℝ) * (siteDist (A.totCenter q₂) y : ℝ))) =
          Real.exp (-((1 / 2 : ℝ) *
            ((siteDist (A.totCenter q₁) y : ℝ) + (siteDist (A.totCenter q₂) y : ℝ)))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (A.totWeight q₁ * Real.exp (-((1 / 2 : ℝ) * (siteDist (A.totCenter q₁) y : ℝ)))) *
            (A.totWeight q₂ * Real.exp (-((1 / 2 : ℝ) * (siteDist (A.totCenter q₂) y : ℝ))))
          = A.totWeight q₁ * A.totWeight q₂ *
              (Real.exp (-((1 / 2 : ℝ) * (siteDist (A.totCenter q₁) y : ℝ))) *
                Real.exp (-((1 / 2 : ℝ) * (siteDist (A.totCenter q₂) y : ℝ)))) := by ring
        _ = _ := by rw [hexp]
    rw [hsq]
    refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => ?_
    have htri : (siteDist (A.totCenter q₁) (A.totCenter q₂) : ℝ) ≤
        (siteDist (A.totCenter q₁) y : ℝ) + (siteDist (A.totCenter q₂) y : ℝ) := by
      have h1 := siteDist_triangle (A.totCenter q₁) y (A.totCenter q₂)
      rw [siteDist_symm y (A.totCenter q₂)] at h1
      exact_mod_cast h1
    have hnn2 : (0 : ℝ) ≤ (siteDist (A.totCenter q₂) y : ℝ) := Nat.cast_nonneg _
    have hexp_le : Real.exp (-((1 / 2 : ℝ) *
          ((siteDist (A.totCenter q₁) y : ℝ) + (siteDist (A.totCenter q₂) y : ℝ)))) ≤
        Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) (A.totCenter q₂) : ℝ))) *
          Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) y : ℝ))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hw_nn : 0 ≤ A.totWeight q₁ * A.totWeight q₂ :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc A.totWeight q₁ * A.totWeight q₂ *
          Real.exp (-((1 / 2 : ℝ) *
            ((siteDist (A.totCenter q₁) y : ℝ) + (siteDist (A.totCenter q₂) y : ℝ))))
        ≤ A.totWeight q₁ * A.totWeight q₂ *
          (Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) (A.totCenter q₂) : ℝ))) *
            Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) y : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_le hw_nn
      _ = _ := by ring
  have hsub_sum : ∀ z : Site D,
      ∑ x : {x : Site D // x ∈ Λ}, Real.exp (-((1 / 4 : ℝ) * (siteDist z x.1 : ℝ))) ≤ L_14 := by
    intro z
    have hattach : (∑ x : {x : Site D // x ∈ Λ},
        Real.exp (-((1 / 4 : ℝ) * (siteDist z x.1 : ℝ)))) =
        ∑ y ∈ Λ, Real.exp (-((1 / 4 : ℝ) * (siteDist z y : ℝ))) :=
      Finset.sum_coe_sort Λ (fun y => Real.exp (-((1 / 4 : ℝ) * (siteDist z y : ℝ))))
    rw [hattach]
    exact sum_exp_neg_siteDist_le (by norm_num : (0 : ℝ) < 1 / 4) Λ z
  have hschur := schur_siteDist_bound (by norm_num : (0 : ℝ) < 1 / 4)
    A.totCenter A.totWeight A.totCenter A.totWeight
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hAtot_mult hAtot_mult
  have hsqrtM : Real.sqrt (((M_mult : ℝ) + 1) * ((M_mult : ℝ) + 1)) = (M_mult : ℝ) + 1 :=
    Real.sqrt_mul_self (by positivity)
  have hv_nn : 0 ≤ A.normV :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsqrtM, A.sum_totWeight_sq, mul_assoc _ (Real.sqrt A.normV), Real.mul_self_sqrt hv_nn] at hschur
  calc ∑ x : {x : Site D // x ∈ Λ}, (β x.1) ^ 2
      ≤ ∑ x : {x : Site D // x ∈ Λ}, ∑ q₁ : ArmFieldIdx A, ∑ q₂ : ArmFieldIdx A,
          A.totWeight q₁ * A.totWeight q₂ *
            Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) (A.totCenter q₂) : ℝ))) *
            Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) x.1 : ℝ))) :=
        Finset.sum_le_sum fun x _ => hpoint x.1
    _ = ∑ q₁ : ArmFieldIdx A, ∑ q₂ : ArmFieldIdx A,
          (A.totWeight q₁ * A.totWeight q₂ *
            Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) (A.totCenter q₂) : ℝ)))) *
          ∑ x : {x : Site D // x ∈ Λ},
            Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) x.1 : ℝ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q₂ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ q₁ : ArmFieldIdx A, ∑ q₂ : ArmFieldIdx A,
          (A.totWeight q₁ * A.totWeight q₂ *
            Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) (A.totCenter q₂) : ℝ)))) *
          L_14 := by
        refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
          mul_le_mul_of_nonneg_left (hsub_sum (A.totCenter q₁)) ?_
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_nonneg _)
    _ = L_14 * ∑ q₁ : ArmFieldIdx A, ∑ q₂ : ArmFieldIdx A,
          A.totWeight q₁ * A.totWeight q₂ *
            Real.exp (-((1 / 4 : ℝ) * (siteDist (A.totCenter q₁) (A.totCenter q₂) : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q₂ _ => mul_comm _ _
    _ ≤ L_14 * (((M_mult : ℝ) + 1) * L_14 * A.normV) :=
        mul_le_mul_of_nonneg_left hschur hL14_nn
    _ = (((M_mult : ℝ) + 1) * L_14 ^ 2) * A.normV := by ring

private lemma trace_psd_add_sq_ge {n : Type*} [Fintype n] [DecidableEq n]
    {γ : Matrix n n ℂ} (hγ : γ.PosSemidef) (hγ1 : γ.trace.re = 1)
    (X Y : Matrix n n ℂ) :
    (1 / 2 : ℝ) * (γ * (Xᴴ * X)).trace.re - (opNorm Y) ^ 2 ≤
      (γ * ((X + Y)ᴴ * (X + Y))).trace.re := by
  have hident : (X + (2 : ℂ) • Y)ᴴ * (X + (2 : ℂ) • Y) =
      (2 : ℂ) • ((X + Y)ᴴ * (X + Y)) + (2 : ℂ) • (Yᴴ * Y) - Xᴴ * X := by
    simp only [conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul]
    have hst2 : star (2 : ℂ) = (2 : ℂ) := by norm_num
    rw [hst2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hpsd0 := p1_tr_prod_nonneg hγ (posSemidef_conjTranspose_mul_self (X + (2 : ℂ) • Y))
  rw [hident, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    trace_sub, trace_add, trace_smul, trace_smul] at hpsd0
  have h2cast : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  simp only [smul_eq_mul, h2cast, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at hpsd0
  have hY_le : (γ * (Yᴴ * Y)).trace.re ≤ (opNorm Y) ^ 2 := by
    have hYY_h : (Yᴴ * Y).IsHermitian := isHermitian_conjTranspose_mul_self Y
    have h1 := (le_abs_self _).trans (abs_trace_psd_mul_herm_le hγ hYY_h)
    rw [hγ1, mul_one] at h1
    refine h1.trans ?_
    unfold opNorm
    calc ‖Yᴴ * Y‖ ≤ ‖Yᴴ‖ * ‖Y‖ := norm_mul_le _ _
      _ = ‖Y‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
  linarith

private lemma kms_T_trace {n : Type*} [Fintype n] [DecidableEq n]
    {γ E E' : Matrix n n ℂ} (hkms : E * γ = γ * E') (B X : Matrix n n ℂ) :
    (γ * ((E' * B - B * E) * X)).trace = (γ * (B * (X * E - E * X))).trace := by
  have h1 : (γ * (E' * B * X)).trace = (γ * (B * (X * E))).trace := by
    calc (γ * (E' * B * X)).trace
        = ((γ * E') * (B * X)).trace := by simp only [Matrix.mul_assoc]
      _ = (E * (γ * B * X)).trace := by rw [← hkms]; simp only [Matrix.mul_assoc]
      _ = ((γ * B * X) * E).trace := trace_mul_comm _ _
      _ = (γ * (B * (X * E))).trace := by simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, h1, Matrix.mul_sub, Matrix.mul_sub, trace_sub]
  simp only [Matrix.mul_assoc]

private lemma lem_8_3_var_from_T_bounds {D d : ℕ} (hd0 : 0 < d) {Λ : Finset (Site D)}
    (γ A_mat : Matrix (Config Λ d) (Config Λ d) ℂ)
    (hγ_psd : γ.PosSemidef) (hγ_tr1 : γ.trace.re = 1) (hA_herm : A_mat.IsHermitian)
    (E_sk E'_sk B_sk T_sk :
      {x : Site D // x ∈ Λ} → Fin d × Fin d → Matrix (Config Λ d) (Config Λ d) ℂ)
    (hT_def : ∀ x k, T_sk x k = E'_sk x k * B_sk x k - B_sk x k * E_sk x k)
    (hkms : ∀ x k, E_sk x k * γ = γ * E'_sk x k)
    (β : Site D → ℝ) (hβ_nn : ∀ y, 0 ≤ β y)
    {v c_eig C_B1 C_TE1 C_β : ℝ}
    (hv_nn : 0 ≤ v) (hc_eig_pos : 0 < c_eig)
    (hCB_nn : 0 ≤ C_B1) (hCTE_nn : 0 ≤ C_TE1) (hCβ_pos : 0 < C_β)
    (hβ_sq_sum : ∑ x : {x : Site D // x ∈ Λ}, (β x.1) ^ 2 ≤ C_β * v)
    (hdressed_floor : (c_eig / 4) * v ≤
      (1 / (d : ℝ) ^ 2) * ∑ x : {x : Site D // x ∈ Λ}, ∑ k : Fin d × Fin d,
        (γ * (B_sk x k * (A_mat * E_sk x k - E_sk x k * A_mat))).trace.re)
    (hB_norm : ∀ x k, opNorm (B_sk x k) ≤ C_B1 * β x.1)
    (hTE_comm_bd : ∀ x₁ k₁ x₂ k₂,
      opNorm ((T_sk x₂ k₂)ᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * (T_sk x₂ k₂)ᴴ) ≤
        C_TE1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ)))) :
    let L_12 : ℝ := ((1 + Real.exp (-(1 / 2 : ℝ))) / (1 - Real.exp (-(1 / 2 : ℝ)))) ^ D
    let C_T_tot : ℝ := C_B1 * C_TE1 * (2 * L_12) * C_β
    ((c_eig / 4) ^ 2 / (C_T_tot + 1)) * v ≤ stateVar γ A_mat := by
  intro L_12 C_T_tot
  have h1ehalf : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hL12_pos : 0 < L_12 := by dsimp only [L_12]; positivity
  have hCT_nn : 0 ≤ C_T_tot := by dsimp only [C_T_tot]; positivity
  have hd_cancel : (1 / (d : ℝ) ^ 2) * ((d : ℝ) * (d : ℝ)) = 1 := by
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    field_simp
  let T : Matrix (Config Λ d) (Config Λ d) ℂ :=
    (((1 / (d : ℝ) ^ 2) : ℝ) : ℂ) •
      ∑ x : {x : Site D // x ∈ Λ}, ∑ k : Fin d × Fin d, T_sk x k
  have hT_kms : ∀ X : Matrix (Config Λ d) (Config Λ d) ℂ,
      (γ * (T * X)).trace =
        (((1 / (d : ℝ) ^ 2) : ℝ) : ℂ) *
          ∑ x : {x : Site D // x ∈ Λ}, ∑ k : Fin d × Fin d,
            (γ * (B_sk x k * (X * E_sk x k - E_sk x k * X))).trace := by
    intro X
    dsimp only [T]
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT_def x k]
    exact kms_T_trace (hkms x k) (B_sk x k) X
  let A_c : Matrix (Config Λ d) (Config Λ d) ℂ :=
    A_mat - (((γ * A_mat).trace.re : ℝ) : ℂ) • 1
  have hTAc_ge : (c_eig / 4) * v ≤ (γ * (T * A_c)).trace.re := by
    rw [hT_kms A_c, Complex.re_ofReal_mul, Complex.re_sum]
    have hAc_comm : ∀ x k, A_c * E_sk x k - E_sk x k * A_c =
        A_mat * E_sk x k - E_sk x k * A_mat := by
      intro x k; dsimp only [A_c]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      abel
    have hinner : ∀ x : {x : Site D // x ∈ Λ},
        (∑ k : Fin d × Fin d, (γ * (B_sk x k * (A_c * E_sk x k - E_sk x k * A_c))).trace).re =
          ∑ k : Fin d × Fin d,
            (γ * (B_sk x k * (A_mat * E_sk x k - E_sk x k * A_mat))).trace.re := by
      intro x; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hAc_comm x k]
    simp_rw [hinner]
    exact hdressed_floor
  have hTTh_le : (γ * (T * Tᴴ)).trace.re ≤ C_T_tot * v := by
    have hTh_eq : Tᴴ = (((1 / (d : ℝ) ^ 2) : ℝ) : ℂ) •
        ∑ x₂ : {x : Site D // x ∈ Λ}, ∑ k₂ : Fin d × Fin d, (T_sk x₂ k₂)ᴴ := by
      dsimp only [T]
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => conjTranspose_sum _ _
    have hpair_bd : ∀ x₁ k₁ x₂ k₂,
        ‖(γ * (B_sk x₁ k₁ * ((T_sk x₂ k₂)ᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * (T_sk x₂ k₂)ᴴ))).trace‖ ≤
          C_B1 * C_TE1 *
            (β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ)))) := by
      intro x₁ k₁ x₂ k₂
      refine (abs_trace_psd_mul_le hγ_psd _).trans ?_
      rw [hγ_tr1, mul_one]
      have hb1 := hB_norm x₁ k₁
      have hb2 := hTE_comm_bd x₁ k₁ x₂ k₂
      unfold opNorm at hb1 hb2 ⊢
      calc ‖B_sk x₁ k₁ * ((T_sk x₂ k₂)ᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * (T_sk x₂ k₂)ᴴ)‖
          ≤ ‖B_sk x₁ k₁‖ * ‖(T_sk x₂ k₂)ᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * (T_sk x₂ k₂)ᴴ‖ :=
            norm_mul_le _ _
        _ ≤ (C_B1 * β x₁.1) *
              (C_TE1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ)))) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) (mul_nonneg hCB_nn (hβ_nn x₁.1))
        _ = _ := by ring
    have hxk_bd : ∀ x₁ k₁,
        ‖(γ * (B_sk x₁ k₁ * (Tᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * Tᴴ))).trace‖ ≤
          C_B1 * C_TE1 *
            ∑ x₂ : {x : Site D // x ∈ Λ},
              β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ))) := by
      intro x₁ k₁
      have hexp_Th : γ * (B_sk x₁ k₁ * (Tᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * Tᴴ)) =
          (((1 / (d : ℝ) ^ 2) : ℝ) : ℂ) •
            ∑ x₂ : {x : Site D // x ∈ Λ}, ∑ k₂ : Fin d × Fin d,
              γ * (B_sk x₁ k₁ * ((T_sk x₂ k₂)ᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * (T_sk x₂ k₂)ᴴ)) := by
        rw [hTh_eq]
        simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      rw [hexp_Th, trace_smul, trace_sum, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      calc (1 / (d : ℝ) ^ 2) *
            ‖∑ x₂ : {x : Site D // x ∈ Λ},
              (∑ k₂ : Fin d × Fin d,
                γ * (B_sk x₁ k₁ *
                  ((T_sk x₂ k₂)ᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * (T_sk x₂ k₂)ᴴ))).trace‖
          ≤ (1 / (d : ℝ) ^ 2) *
              ∑ x₂ : {x : Site D // x ∈ Λ}, ∑ k₂ : Fin d × Fin d,
                ‖(γ * (B_sk x₁ k₁ *
                  ((T_sk x₂ k₂)ᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * (T_sk x₂ k₂)ᴴ))).trace‖ := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun x₂ _ => ?_)) (by positivity)
            rw [trace_sum]; exact norm_sum_le _ _
        _ ≤ (1 / (d : ℝ) ^ 2) *
              ∑ x₂ : {x : Site D // x ∈ Λ}, ∑ _k₂ : Fin d × Fin d,
                C_B1 * C_TE1 *
                  (β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun k₂ _ => hpair_bd x₁ k₁ x₂ k₂)
              (by positivity)
        _ = C_B1 * C_TE1 *
              ∑ x₂ : {x : Site D // x ∈ Λ},
                β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum]
            calc (1 / (d : ℝ) ^ 2) *
                  (((d : ℝ) * (d : ℝ)) *
                    (C_B1 * C_TE1 *
                      ∑ x₂ : {x : Site D // x ∈ Λ},
                        β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ)))))
                = ((1 / (d : ℝ) ^ 2) * ((d : ℝ) * (d : ℝ))) *
                    (C_B1 * C_TE1 *
                      ∑ x₂ : {x : Site D // x ∈ Λ},
                        β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ)))) := by
                  ring
              _ = _ := by rw [hd_cancel, one_mul]
    have hmult1 : ∀ y : Site D,
        (Finset.univ.filter fun x : {x : Site D // x ∈ Λ} => x.1 = y).card ≤ 1 := by
      intro y
      refine Finset.card_le_one.mpr fun a ha b hb => Subtype.ext ?_
      rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
    have hschur1 := schur_siteDist_bound (by norm_num : (0 : ℝ) < 1 / 2)
      (Subtype.val : {x : Site D // x ∈ Λ} → Site D) (fun x => β x.1)
      (Subtype.val : {x : Site D // x ∈ Λ} → Site D) (fun x => β x.1)
      (fun x => hβ_nn x.1) (fun x => hβ_nn x.1) hmult1 hmult1
    have hsqrt22 : Real.sqrt ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 1)) = 2 := by
      rw [Real.sqrt_mul_self (by positivity)]; norm_num
    rw [hsqrt22, mul_assoc _ (Real.sqrt _),
      Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hschur1
    have hCBTE_nn : 0 ≤ C_B1 * C_TE1 := mul_nonneg hCB_nn hCTE_nn
    calc (γ * (T * Tᴴ)).trace.re
        ≤ ‖(γ * (T * Tᴴ)).trace‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ (1 / (d : ℝ) ^ 2) *
            ∑ x₁ : {x : Site D // x ∈ Λ}, ∑ k₁ : Fin d × Fin d,
              ‖(γ * (B_sk x₁ k₁ * (Tᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * Tᴴ))).trace‖ := by
          rw [hT_kms Tᴴ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x₁ _ => norm_sum_le _ _))
            (by positivity)
      _ ≤ (1 / (d : ℝ) ^ 2) *
            ∑ x₁ : {x : Site D // x ∈ Λ}, ∑ _k₁ : Fin d × Fin d,
              (C_B1 * C_TE1 *
                ∑ x₂ : {x : Site D // x ∈ Λ},
                  β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun k₁ _ => hxk_bd x₁ k₁)
            (by positivity)
      _ = C_B1 * C_TE1 *
            ∑ x₁ : {x : Site D // x ∈ Λ}, ∑ x₂ : {x : Site D // x ∈ Λ},
              β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum]
          calc (1 / (d : ℝ) ^ 2) *
                (((d : ℝ) * (d : ℝ)) *
                  (C_B1 * C_TE1 *
                    ∑ x₁ : {x : Site D // x ∈ Λ}, ∑ x₂ : {x : Site D // x ∈ Λ},
                      β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ)))))
              = ((1 / (d : ℝ) ^ 2) * ((d : ℝ) * (d : ℝ))) *
                  (C_B1 * C_TE1 *
                    ∑ x₁ : {x : Site D // x ∈ Λ}, ∑ x₂ : {x : Site D // x ∈ Λ},
                      β x₁.1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ)))) := by
                ring
            _ = _ := by rw [hd_cancel, one_mul]
      _ ≤ C_B1 * C_TE1 * ((2 * L_12) * ∑ x : {x : Site D // x ∈ Λ}, (β x.1) ^ 2) :=
          mul_le_mul_of_nonneg_left hschur1 hCBTE_nn
      _ ≤ C_B1 * C_TE1 * ((2 * L_12) * (C_β * v)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hβ_sq_sum (by positivity)) hCBTE_nn
      _ = C_T_tot * v := by dsimp only [C_T_tot]; ring
  let S_γ := CFC.sqrt γ
  have hγ_nn : (0 : Matrix _ _ ℂ) ≤ γ := hγ_psd.nonneg
  have hS_herm : S_γ.IsHermitian := (CFC.sqrt_nonneg γ).posSemidef.isHermitian
  have hSS : S_γ * S_γ = γ := CFC.sqrt_mul_sqrt_self γ hγ_nn
  let M₁ := Tᴴ * S_γ
  let M₂ := A_c * S_γ
  have hM₂_sq : (hsNorm M₂) ^ 2 = stateVar γ A_mat :=
    stateVar_eq_hsNorm_sq hγ_psd hγ_tr1 hA_herm
  have hM₁_sq : (hsNorm M₁) ^ 2 = (γ * (T * Tᴴ)).trace.re := by
    rw [hsNorm_sq]
    have hcyc : (M₁ᴴ * M₁).trace = (γ * (T * Tᴴ)).trace := by
      dsimp only [M₁]
      calc ((Tᴴ * S_γ)ᴴ * (Tᴴ * S_γ)).trace
          = ((S_γ * (T * Tᴴ)) * S_γ).trace := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose, hS_herm.eq]
            simp only [Matrix.mul_assoc]
        _ = (S_γ * (S_γ * (T * Tᴴ))).trace := trace_mul_comm _ _
        _ = (γ * (T * Tᴴ)).trace := by rw [← Matrix.mul_assoc S_γ S_γ, hSS]
    rw [hcyc]
  have hM₁M₂_tr : (M₁ᴴ * M₂).trace = (γ * (T * A_c)).trace := by
    dsimp only [M₁, M₂]
    calc ((Tᴴ * S_γ)ᴴ * (A_c * S_γ)).trace
        = ((S_γ * (T * A_c)) * S_γ).trace := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, hS_herm.eq]
          simp only [Matrix.mul_assoc]
      _ = (S_γ * (S_γ * (T * A_c))).trace := trace_mul_comm _ _
      _ = (γ * (T * A_c)).trace := by rw [← Matrix.mul_assoc S_γ S_γ, hSS]
  have hvar_nn : 0 ≤ stateVar γ A_mat := by
    rw [← hM₂_sq]; exact sq_nonneg _
  by_cases hv_pos : 0 < v
  · have hcs_ineq : (c_eig / 4) * v ≤ hsNorm M₁ * hsNorm M₂ := by
      calc (c_eig / 4) * v
          ≤ (γ * (T * A_c)).trace.re := hTAc_ge
        _ ≤ ‖(γ * (T * A_c)).trace‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ = ‖(M₁ᴴ * M₂).trace‖ := by rw [hM₁M₂_tr]
        _ ≤ hsNorm M₁ * hsNorm M₂ := cauchy_schwarz_hs_trace M₁ M₂
    have hsq_ineq : ((c_eig / 4) * v) ^ 2 ≤ ((C_T_tot + 1) * v) * stateVar γ A_mat := by
      calc ((c_eig / 4) * v) ^ 2
          ≤ (hsNorm M₁ * hsNorm M₂) ^ 2 := pow_le_pow_left₀ (by positivity) hcs_ineq 2
        _ = (hsNorm M₁) ^ 2 * (hsNorm M₂) ^ 2 := mul_pow _ _ 2
        _ = (γ * (T * Tᴴ)).trace.re * stateVar γ A_mat := by rw [hM₁_sq, hM₂_sq]
        _ ≤ ((C_T_tot + 1) * v) * stateVar γ A_mat :=
            mul_le_mul_of_nonneg_right (hTTh_le.trans (by nlinarith)) hvar_nn
    have hcancel : (c_eig / 4) ^ 2 * v ≤ (C_T_tot + 1) * stateVar γ A_mat := by
      have h1 : ((c_eig / 4) ^ 2 * v) * v ≤
          ((C_T_tot + 1) * stateVar γ A_mat) * v := by
        calc ((c_eig / 4) ^ 2 * v) * v
            = ((c_eig / 4) * v) ^ 2 := by ring
          _ ≤ ((C_T_tot + 1) * v) * stateVar γ A_mat := hsq_ineq
          _ = ((C_T_tot + 1) * stateVar γ A_mat) * v := by ring
      exact le_of_mul_le_mul_right h1 hv_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · have hv0 : v = 0 := le_antisymm (not_lt.mp hv_pos) hv_nn
    rw [hv0, mul_zero]
    exact hvar_nn

/-- Lemma 8.3 (`lem:D-var`, uniform): for fixed model, geometry, and field/generator parameters,
there exists a uniform constant `c₀ > 0` (independent of `Λ, H, geom, A, F` and of `t ∈ [0, 1]`,
with no thermal correlation-decay hypothesis) such that
`(log Z)''(t) = Var_{γ_t}(A) ≥ c₀ v`. -/
theorem lem_8_3_variance_floor_proof (D d p R_H maxDeg R_A m_max L_max : ℕ)
    (J_H J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + 2) J_H) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
        (geom : ArmGeometry Λ p) (B : SiteBasis d)
        (A : ArmCanonicalField geom B R_A L_max J_A)
        (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        mF ≤ m_max →
        (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
        let F := (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod
        let Ω := psdSqrt (gibbsState H.total)
        let ρ₀ := F * gibbsState H.total * Fᴴ
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          deriv (deriv (fun τ => Real.log (tiltedZ ρ₀ A.toMatrix τ))) t =
            stateVar (tiltedGamma ρ₀ A.toMatrix F Ω t) A.toMatrix ∧
          c₀ * A.normV ≤ stateVar (tiltedGamma ρ₀ A.toMatrix F Ω t) A.toMatrix := by
  have _ := hD
  have hd0 : 0 < d := by omega
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1ehalf : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1e4 : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let L_cap : ℕ := p * L_max
  let M_mult : ℕ := max 1 L_cap
  let J_cap : ℝ := max J_A 1
  have hJcap_nn : 0 ≤ J_cap := by positivity
  let prof0 : ℝ → ℝ := fieldProfile D d R_A
  have hprof0_pos : ∀ lam, 0 < lam → 0 < prof0 lam := fun _ hlam => fieldProfile_pos hd0 hlam
  -- Step 1: Obtain uniform local ball eigenvalue floor `c_eig > 0`!
  rcases lem_8_3_local_eig_floor D d p R_H maxDeg R_A m_max L_max J_H J_A hd hp hJH hJA hLoc
    with ⟨c_eig, hc_eig_pos, heig_floor⟩
  -- Step 2: Build single-site uniform profiles for `E_op μ U` and `E_op μ U - U` (`0 < μ ≤ 1`)!
  let prof_site : ℝ → ℝ := fun _ => 1
  have hprof_site_pos : ∀ lam, 0 < lam → 0 < prof_site lam := fun _ _ => zero_lt_one
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_site hJcap_nn hprof0_pos hprof_site_pos
    with ⟨_, prof_Q0, _, hprof_Q0_pos, hconj_Q0⟩
  rcases gaussSmear_allShells_unif hd0 hLoc prof_Q0 hprof_Q0_pos
    with ⟨prof_GS0, hprof_GS0_pos, hgs0⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_GS0 hJcap_nn hprof0_pos hprof_GS0_pos
    with ⟨_, prof_E0, _, hprof_E0_pos, hconj_E0⟩
  rcases gaussSmear_sub_self_allShells hd0 hJH hLoc prof_Q0 hprof_Q0_pos
    with ⟨prof_GSdiff0, hprof_GSdiff0_pos, hgsdiff0⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_GSdiff0 hJcap_nn hprof0_pos hprof_GSdiff0_pos
    with ⟨_, prof_Ediff0, _, hprof_Ediff0_pos, hconj_Ediff0⟩
  let L_14 : ℝ := ((1 + Real.exp (-(1 / 4 : ℝ))) / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ D
  let C_β : ℝ := ((M_mult : ℝ) + 1) * L_14 ^ 2
  have hCβ_pos : 0 < C_β := by dsimp only [C_β, L_14]; positivity
  let C_comm_diff : ℝ := 2 * prof0 1 * prof_Ediff0 1 / (1 - Real.exp (-(1 / 2 : ℝ))) ^ 2
  have hCcomm_diff_pos : 0 < C_comm_diff := by
    have := hprof0_pos 1 zero_lt_one; have := hprof_Ediff0_pos 1 zero_lt_one
    dsimp only [C_comm_diff]; positivity
  -- Choose `μ₁ ∈ (0, 1]` small so replacement `U_{x,k} → E_{x,k}` loses at most `(c_eig / 4) * v`!
  let μ₁ : ℝ := min 1 (Real.sqrt (c_eig / (4 * (C_comm_diff ^ 2 * C_β + 1))))
  have hμ₁_pos : 0 < μ₁ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hμ₁_le1 : μ₁ ≤ 1 := min_le_left _ _
  -- Step 3: Build `E'_op μ₁ U` profile and `B_idx`, `T_idx` shell profiles at fixed `μ₁`!
  rcases exp_conj_gaussSmear_allShells hd0 hLoc μ₁ hμ₁_pos prof_Q0 hprof_Q0_pos
    with ⟨prof_expGS1, hprof_expGS1_pos, hexpgs1⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_expGS1 hJcap_nn hprof0_pos hprof_expGS1_pos
    with ⟨_, prof_E'1, _, hprof_E'1_pos, hconj_E'1⟩
  let prof_B1 : ℝ → ℝ := fun lam =>
    2 * prof_E0 (lam + 2) * prof0 (2 * lam + 3) / (1 - Real.exp (-1)) ^ 2
  have hprof_B1_pos : ∀ lam, 0 < lam → 0 < prof_B1 lam := by
    intro lam hlam
    have := hprof_E0_pos (lam + 2) (by linarith)
    have := hprof0_pos (2 * lam + 3) (by linarith)
    dsimp only [prof_B1]; positivity
  let prof_EB1' : ℝ → ℝ := fun lam =>
    (prof_E'1 (lam + 1) * prof_B1 (lam + 1)) / (1 - Real.exp (-1)) ^ 2
  let prof_BE1 : ℝ → ℝ := fun lam =>
    (prof_B1 (lam + 1) * prof_E0 (lam + 1)) / (1 - Real.exp (-1)) ^ 2
  let prof_T1 : ℝ → ℝ := fun lam => prof_EB1' lam + prof_BE1 lam
  have hprof_T1_pos : ∀ lam, 0 < lam → 0 < prof_T1 lam := by
    intro lam hlam
    have := hprof_E'1_pos (lam + 1) (by linarith)
    have := hprof_B1_pos (lam + 1) (by linarith)
    have := hprof_E0_pos (lam + 1) (by linarith)
    dsimp only [prof_T1, prof_EB1', prof_BE1]; positivity
  let C_B1 : ℝ := prof_B1 1 / (1 - Real.exp (-1))
  let C_TE1 : ℝ := 2 * prof_T1 1 * prof_E0 1 / (1 - Real.exp (-(1 / 2 : ℝ))) ^ 2
  let L_12 : ℝ := ((1 + Real.exp (-(1 / 2 : ℝ))) / (1 - Real.exp (-(1 / 2 : ℝ)))) ^ D
  let C_T_tot : ℝ := C_B1 * C_TE1 * (2 * L_12) * C_β
  have hCT_pos : 0 < C_T_tot := by
    have := hprof_B1_pos 1 zero_lt_one
    have := hprof_T1_pos 1 zero_lt_one
    have := hprof_E0_pos 1 zero_lt_one
    dsimp only [C_T_tot, C_B1, C_TE1, L_12]; positivity
  let c₀ : ℝ := (c_eig / 4) ^ 2 / (C_T_tot + 1)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨c₀, hc₀_pos, ?_⟩
  -- Step 4: Uniform proof for arbitrary `(Λ, H, geom, B, A, mF, Fgens)` and `t ∈ [0, 1]`!
  intro Λ H geom B A mF Fgens hrange hstr hdeg hmF hFgens F Ω ρ₀ t ht0 ht1
  have hne_cfg : Nonempty (Config Λ d) := config_nonempty hd0 Λ
  have hH : H.total.IsHermitian := H.total_isHermitian
  have hA_herm : A.toMatrix.IsHermitian := armCanonicalField_isHermitian A
  have hL_le : L_max ≤ L_cap := by
    dsimp only [L_cap]; simpa using Nat.mul_le_mul_right L_max hp
  have hJA_le : J_A ≤ J_cap := le_max_left J_A 1
  have hF_adm_m : IsAdmissibleLineEvol geom m_max L_cap prof0 J_cap F :=
    (isAdmissibleLineEvol_of_boundedArmGens geom Fgens hFgens).mono
      hmF hL_le (fun _ _ => le_rfl) hJA_le
  have hF_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap F :=
    hF_adm_m.mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
  have hF_unit : IsUnit F :=
    (hF_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le)).1
  have hρ₀_eq : ρ₀ = F * (Ω * Ωᴴ) * Fᴴ := by
    dsimp only [ρ₀, Ω]
    rw [@psdSqrt_gibbsState_mul_self _ _ _ hne_cfg _ hH]
  have hZt : 0 < tiltedZ ρ₀ A.toMatrix t :=
    @tiltedZ_pos _ _ _ hne_cfg _ _ _ hH hA_herm hF_unit t
  -- Conjunct 1: exact second derivative identity `(log Z)''(t) = Var_{γ_t}(A)`!
  refine ⟨lem_8_3_second_deriv ρ₀ A.toMatrix F Ω hA_herm hρ₀_eq t hZt, ?_⟩
  -- Conjunct 2: uniform variance floor `c₀ * A.normV ≤ stateVar γ_t A.toMatrix`!
  let γ := tiltedGamma ρ₀ A.toMatrix F Ω t
  rcases tiltedGamma_psd_and_trace ρ₀ A.toMatrix F Ω hA_herm hρ₀_eq t hZt with ⟨hγ_psd, hγ_tr1⟩
  have hexpAt_adm : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
      (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A.toMatrix))) :=
    IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
      ((A.totScalar : ℝ) : ℂ) A.totCenter A.totWeight
      (fun q => ⟨q.1, A.totCenter_mem_K q⟩) A.totLevel_bound
      (fun q => ⟨abs_nonneg _,
        (((A.arm q.1).coeff_bound q.2).trans (A.arm_coeff q.1)).trans hJA_le⟩)
      (armCanonicalField_allShells A)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
  let J_t := tiltedJ A.toMatrix F t
  have hJt_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap J_t :=
    (hexpAt_adm.mul hF_adm_m).mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
  rcases hJt_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le) with ⟨hJt_unit, hJtinv_adm⟩
  rcases hJt_adm.isUnit_conjTranspose_and_inv (fun lam hlam => (hprof0_pos lam hlam).le)
    with ⟨hJth_unit, hJthinv_adm⟩
  have hJt_mul_inv : J_t * J_t⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J_t ((Matrix.isUnit_iff_isUnit_det J_t).mp hJt_unit)
  have hJt_inv_mul : J_t⁻¹ * J_t = 1 :=
    Matrix.nonsing_inv_mul J_t ((Matrix.isUnit_iff_isUnit_det J_t).mp hJt_unit)
  have hJtinv_inv : (J_t⁻¹)⁻¹ = J_t := Matrix.inv_eq_right_inv hJt_inv_mul
  have hJth_inv_mul : (J_tᴴ)⁻¹ * J_tᴴ = 1 :=
    Matrix.nonsing_inv_mul J_tᴴ ((Matrix.isUnit_iff_isUnit_det J_tᴴ).mp hJth_unit)
  have hJthinv_inv : ((J_tᴴ)⁻¹)⁻¹ = J_tᴴ := Matrix.inv_eq_right_inv hJth_inv_mul
  -- Single-site Weyl commutator floor:
  have hweyl_floor := lem_8_3_weyl_comm_floor hd A hγ_psd hc_eig_pos.le
    (heig_floor H geom B A mF Fgens hrange hstr hdeg hmF hFgens t ht0 ht1)
  -- Define `U_sk`, `E_sk`, `E'_sk`, `B_sk`, `T_sk` for `(x, k) : {x // x ∈ Λ} × (Fin d × Fin d)`:
  let U_sk : {x : Site D // x ∈ Λ} → Fin d × Fin d → Matrix (Config Λ d) (Config Λ d) ℂ :=
    fun x k => siteEmbed x (weylUnitary hd0 k)
  let E_sk : {x : Site D // x ∈ Λ} → Fin d × Fin d → Matrix (Config Λ d) (Config Λ d) ℂ :=
    fun x k => dressedE hH J_t μ₁ (U_sk x k)
  let E'_sk : {x : Site D // x ∈ Λ} → Fin d × Fin d → Matrix (Config Λ d) (Config Λ d) ℂ :=
    fun x k => dressedE' hH J_t μ₁ (U_sk x k)
  let B_sk : {x : Site D // x ∈ Λ} → Fin d × Fin d → Matrix (Config Λ d) (Config Λ d) ℂ :=
    fun x k => (A.toMatrix * E_sk x k - E_sk x k * A.toMatrix)ᴴ
  let T_sk : {x : Site D // x ∈ Λ} → Fin d × Fin d → Matrix (Config Λ d) (Config Λ d) ℂ :=
    fun x k => E'_sk x k * B_sk x k - B_sk x k * E_sk x k
  let β : Site D → ℝ := fun y =>
    ∑ q : ArmFieldIdx A,
      A.totWeight q * Real.exp (-((1 / 2 : ℝ) * (siteDist (A.totCenter q) y : ℝ)))
  have hβ_nn : ∀ y, 0 ≤ β y := fun y =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hβ_sq_sum : ∑ x : {x : Site D // x ∈ Λ}, (β x.1) ^ 2 ≤ C_β * A.normV :=
    sum_beta_sq_le A
  let A_ns := A.toMatrix - ((A.totScalar : ℝ) : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ)
  have hA_ns_sh : HasAllShellWeights A.totCenter A.totWeight prof0 A_ns :=
    armCanonicalField_allShells A
  -- Shell weights for `U_sk x k`, `E_sk x k`, `E'_sk x k`, `E_sk x k - U_sk x k`, `B_sk x k`, `T_sk x k`:
  have hU_sh : ∀ x k, HasAllShellWeights (fun _ : Unit => x.1) (fun _ => 1) prof_site (U_sk x k) := by
    intro x k
    have hsub : ({x.1} : Finset (Site D)) ⊆ (Λ.filter fun y => siteDist y x.1 ≤ 0) := by
      intro y hy; rw [Finset.mem_singleton.mp hy]
      exact Finset.mem_filter.mpr ⟨x.2, by simp [siteDist_self]⟩
    have hsupp := SupportedOn.mono hsub (supportedOn_siteEmbed x (weylUnitary hd0 k))
    have hnorm : opNorm (U_sk x k) ≤ 1 := by
      apply opNorm_le_one_of_conjTranspose_mul_self
      dsimp only [U_sk]
      rw [siteEmbed_conjTranspose, siteEmbed_mul, weylUnitary_conjTranspose_mul_self hd0 k,
        siteEmbed_one]
    have h0 := supportedOn_ball_allShells x.1 0 hsupp hnorm
    simpa [prof_site] using h0
  have hQ_sh : ∀ x k, HasAllShellWeights (fun _ : Unit => x.1) (fun _ => 1) prof_Q0
      (J_t⁻¹ * U_sk x k * J_t) := by
    intro x k
    have heq : J_t⁻¹ * U_sk x k * J_t = J_t⁻¹ * U_sk x k * (J_t⁻¹)⁻¹ := by rw [hJtinv_inv]
    rw [heq]
    exact (hconj_Q0 geom (fun _ => x.1) (fun _ => 1) _ J_t⁻¹ hJtinv_adm).2 (hU_sh x k)
  have hE_sh : ∀ x k, HasAllShellWeights (fun _ : Unit => x.1) (fun _ => 1) prof_E0 (E_sk x k) :=
    fun x k => (hconj_E0 geom (fun _ => x.1) (fun _ => 1) _ J_t hJt_adm).2
      (hgs0 H hrange hstr hdeg (fun _ => x.1) (fun _ => 1) (fun _ => zero_le_one)
        hμ₁_pos hμ₁_le1 _ (hQ_sh x k))
  have hE'_sh : ∀ x k, HasAllShellWeights (fun _ : Unit => x.1) (fun _ => 1) prof_E'1 (E'_sk x k) := by
    intro x k
    have heq : E'_sk x k = (J_tᴴ)⁻¹ *
        (NormedSpace.exp H.total * gaussSmear hH μ₁ (J_t⁻¹ * U_sk x k * J_t) *
          NormedSpace.exp (-H.total)) *
        ((J_tᴴ)⁻¹)⁻¹ := by
      dsimp only [E'_sk, dressedE']; rw [hJthinv_inv]
    rw [heq]
    exact (hconj_E'1 geom (fun _ => x.1) (fun _ => 1) _ (J_tᴴ)⁻¹ hJthinv_adm).2
      (hexpgs1 H hrange hstr hdeg (fun _ => x.1) (fun _ => 1) (fun _ => zero_le_one) _ (hQ_sh x k))
  have hcomm_diff_bd : ∀ x k,
      opNorm ((A.toMatrix * E_sk x k - E_sk x k * A.toMatrix) -
        (A.toMatrix * U_sk x k - U_sk x k * A.toMatrix)) ≤
        C_comm_diff * μ₁ * β x.1 := by
    intro x k
    let Q := J_t⁻¹ * U_sk x k * J_t
    have hJQ : J_t * Q * J_t⁻¹ = U_sk x k := by
      dsimp only [Q]
      calc J_t * (J_t⁻¹ * U_sk x k * J_t) * J_t⁻¹
          = (J_t * J_t⁻¹) * U_sk x k * (J_t * J_t⁻¹) := by simp only [Matrix.mul_assoc]
        _ = U_sk x k := by rw [hJt_mul_inv, Matrix.one_mul, Matrix.mul_one]
    have hsm_eq : ((μ₁⁻¹ : ℝ) : ℂ) • (E_sk x k - U_sk x k) =
        J_t * (((μ₁⁻¹ : ℝ) : ℂ) • (gaussSmear hH μ₁ Q - Q)) * J_t⁻¹ := by
      dsimp only [E_sk, dressedE, Q]
      conv_lhs => arg 2; arg 2; rw [← hJQ]
      dsimp only [Q]
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hdiff_sh : HasAllShellWeights (fun _ : Unit => x.1) (fun _ => 1) prof_Ediff0
        (((μ₁⁻¹ : ℝ) : ℂ) • (E_sk x k - U_sk x k)) := by
      rw [hsm_eq]
      exact (hconj_Ediff0 geom (fun _ => x.1) (fun _ => 1) _ J_t hJt_adm).2
        (hgsdiff0 H hrange hstr hdeg (fun _ => x.1) (fun _ => 1) (fun _ => zero_le_one)
          hμ₁_pos hμ₁_le1 Q (hQ_sh x k))
    have hcomm_inv := opNorm_comm_shellWeights_sum_le
      A.totCenter A.totWeight (fun _ : Unit => x.1) (fun _ => 1)
      (hprof0_pos 1 zero_lt_one).le (hprof_Ediff0_pos 1 zero_lt_one).le zero_lt_one
      (fun _ => abs_nonneg _) (fun _ => zero_le_one)
      (hA_ns_sh 1 zero_lt_one) (hdiff_sh 1 zero_lt_one)
    simp only [Fintype.sum_unique, mul_one] at hcomm_inv
    have hrew : (A.toMatrix * E_sk x k - E_sk x k * A.toMatrix) -
          (A.toMatrix * U_sk x k - U_sk x k * A.toMatrix) =
        ((μ₁ : ℝ) : ℂ) •
          (A_ns * (((μ₁⁻¹ : ℝ) : ℂ) • (E_sk x k - U_sk x k)) -
            (((μ₁⁻¹ : ℝ) : ℂ) • (E_sk x k - U_sk x k)) * A_ns) := by
      have h1 : (A.toMatrix * E_sk x k - E_sk x k * A.toMatrix) -
            (A.toMatrix * U_sk x k - U_sk x k * A.toMatrix) =
          A_ns * (E_sk x k - U_sk x k) - (E_sk x k - U_sk x k) * A_ns := by
        dsimp only [A_ns]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_sub]
        abel
      rw [h1]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hμ₁_pos.ne', Complex.ofReal_one, one_smul]
    rw [hrew]
    unfold opNorm at hcomm_inv ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ₁_pos.le]
    calc μ₁ * ‖A_ns * (((μ₁⁻¹ : ℝ) : ℂ) • (E_sk x k - U_sk x k)) -
            (((μ₁⁻¹ : ℝ) : ℂ) • (E_sk x k - U_sk x k)) * A_ns‖
        ≤ μ₁ * (C_comm_diff * β x.1) := mul_le_mul_of_nonneg_left hcomm_inv hμ₁_pos.le
      _ = C_comm_diff * μ₁ * β x.1 := by ring
  -- Dressed commutator lower bound: `≥ (c_eig / 4) * A.normV`!
  have hdressed_floor : (c_eig / 4) * A.normV ≤
      (1 / (d : ℝ) ^ 2) * ∑ x : {x : Site D // x ∈ Λ}, ∑ k : Fin d × Fin d,
        (γ * (B_sk x k * (A.toMatrix * E_sk x k - E_sk x k * A.toMatrix))).trace.re := by
    have hpt : ∀ x k,
        (1 / 2 : ℝ) * (γ * ((A.toMatrix * U_sk x k - U_sk x k * A.toMatrix)ᴴ *
            (A.toMatrix * U_sk x k - U_sk x k * A.toMatrix))).trace.re -
          (C_comm_diff * μ₁ * β x.1) ^ 2 ≤
        (γ * (B_sk x k * (A.toMatrix * E_sk x k - E_sk x k * A.toMatrix))).trace.re := by
      intro x k
      let X := A.toMatrix * U_sk x k - U_sk x k * A.toMatrix
      let Y := (A.toMatrix * E_sk x k - E_sk x k * A.toMatrix) - X
      have hXY : X + Y = A.toMatrix * E_sk x k - E_sk x k * A.toMatrix := add_sub_cancel _ _
      have h1 := trace_psd_add_sq_ge hγ_psd hγ_tr1 X Y
      rw [hXY] at h1
      have hY_sq : (opNorm Y) ^ 2 ≤ (C_comm_diff * μ₁ * β x.1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg Y) (hcomm_diff_bd x k) 2
      dsimp only [B_sk]
      linarith
    have hsum_pt :
        (1 / 2 : ℝ) * ((1 / (d : ℝ) ^ 2) * ∑ x : {x : Site D // x ∈ Λ}, ∑ k : Fin d × Fin d,
            (γ * ((A.toMatrix * U_sk x k - U_sk x k * A.toMatrix)ᴴ *
              (A.toMatrix * U_sk x k - U_sk x k * A.toMatrix))).trace.re) -
          (1 / (d : ℝ) ^ 2) * ∑ x : {x : Site D // x ∈ Λ}, ∑ _k : Fin d × Fin d,
            (C_comm_diff * μ₁ * β x.1) ^ 2 ≤
        (1 / (d : ℝ) ^ 2) * ∑ x : {x : Site D // x ∈ Λ}, ∑ k : Fin d × Fin d,
          (γ * (B_sk x k * (A.toMatrix * E_sk x k - E_sk x k * A.toMatrix))).trace.re := by
      have hle := Finset.sum_le_sum (s := Finset.univ) fun (x : {x : Site D // x ∈ Λ}) _ =>
        Finset.sum_le_sum (s := Finset.univ) fun (k : Fin d × Fin d) _ => hpt x k
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 / (d : ℝ) ^ 2 by positivity)
      refine (le_of_eq ?_).trans hmul
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have herr_le : (1 / (d : ℝ) ^ 2) * ∑ x : {x : Site D // x ∈ Λ}, ∑ _k : Fin d × Fin d,
          (C_comm_diff * μ₁ * β x.1) ^ 2 ≤ (c_eig / 4) * A.normV := by
      have hd_ne : (d : ℝ) ^ 2 ≠ 0 := by positivity
      have hsimp : (1 / (d : ℝ) ^ 2) * ∑ x : {x : Site D // x ∈ Λ}, ∑ _k : Fin d × Fin d,
            (C_comm_diff * μ₁ * β x.1) ^ 2 =
          (C_comm_diff ^ 2 * μ₁ ^ 2) * ∑ x : {x : Site D // x ∈ Λ}, (β x.1) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        have hpull : ∀ x : {x : Site D // x ∈ Λ},
            ((d : ℝ) * (d : ℝ)) * (C_comm_diff * μ₁ * β x.1) ^ 2 =
              ((d : ℝ) ^ 2 * (C_comm_diff ^ 2 * μ₁ ^ 2)) * (β x.1) ^ 2 := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        field_simp
      rw [hsimp]
      have hμ_sq : μ₁ ^ 2 ≤ c_eig / (4 * (C_comm_diff ^ 2 * C_β + 1)) := by
        have h1 : μ₁ ≤ Real.sqrt (c_eig / (4 * (C_comm_diff ^ 2 * C_β + 1))) := min_le_right _ _
        have h2 := pow_le_pow_left₀ hμ₁_pos.le h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hv_nn : 0 ≤ A.normV :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (C_comm_diff ^ 2 * μ₁ ^ 2) * ∑ x : {x : Site D // x ∈ Λ}, (β x.1) ^ 2
          ≤ (C_comm_diff ^ 2 * μ₁ ^ 2) * (C_β * A.normV) :=
            mul_le_mul_of_nonneg_left hβ_sq_sum (by positivity)
        _ = ((C_comm_diff ^ 2 * C_β) * μ₁ ^ 2) * A.normV := by ring
        _ ≤ ((C_comm_diff ^ 2 * C_β + 1) * (c_eig / (4 * (C_comm_diff ^ 2 * C_β + 1)))) *
              A.normV :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith) hμ_sq (sq_nonneg μ₁) (by positivity)) hv_nn
        _ = (c_eig / 4) * A.normV := by
            have hden : C_comm_diff ^ 2 * C_β + 1 ≠ 0 := by positivity
            field_simp
    linarith
  -- Shell weights for `B_sk x k` and `(T_sk x k)ᴴ`:
  have hB_sh : ∀ x k, HasAllShellWeights (fun _ : Unit => x.1) (fun _ => β x.1)
      prof_B1 (B_sk x k) := by
    intro x k
    have hcomm_sh := HasAllShellWeights.comm_left (fun _ => zero_le_one) (fun _ => abs_nonneg _)
      (fun μ hμ => (hprof_E0_pos μ hμ).le) (fun μ hμ => (hprof0_pos μ hμ).le)
      (hE_sh x k) hA_ns_sh
    have hw_eq : (fun _ : Unit => (1 : ℝ) * ∑ q : ArmFieldIdx A,
        A.totWeight q * Real.exp (-((siteDist x.1 (A.totCenter q) : ℝ) / 2))) =
        fun _ => β x.1 := by
      funext _; rw [one_mul]; dsimp only [β]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [siteDist_symm x.1 (A.totCenter q)]
      congr 2; ring
    have hcomm_sh' : HasAllShellWeights (fun _ : Unit => x.1) (fun _ => β x.1)
        prof_B1 (E_sk x k * A_ns - A_ns * E_sk x k) := by
      rw [← hw_eq]
      exact hcomm_sh
    have hB_eq : B_sk x k = (-1 : ℂ) • (E_sk x k * A_ns - A_ns * E_sk x k)ᴴ := by
      dsimp only [B_sk, A_ns]
      rw [neg_one_smul, ← conjTranspose_neg]
      congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hB_eq]
    intro lam hlam
    have hsm := (hcomm_sh' lam hlam).conjTranspose.smul (fun _ => hβ_nn x.1)
      (hprof_B1_pos lam hlam).le (K := 1) (-1 : ℂ) (by simp)
    rwa [one_mul] at hsm
  have hB_norm : ∀ x k, opNorm (B_sk x k) ≤ C_B1 * β x.1 := by
    intro x k
    have h1 := (hB_sh x k 1 zero_lt_one).opNorm_le_sum_weights (fun _ => hβ_nn x.1)
      (hprof_B1_pos 1 zero_lt_one).le zero_lt_one
    simpa [C_B1] using h1
  have hTh_sh : ∀ x k, HasAllShellWeights (fun _ : Unit => x.1) (fun _ => β x.1)
      prof_T1 ((T_sk x k)ᴴ) := by
    intro x k
    have hm1 := HasAllShellWeights.mul_single_center x.1 zero_le_one (hβ_nn x.1)
      (fun μ hμ => (hprof_E'1_pos μ hμ).le) (fun μ hμ => (hprof_B1_pos μ hμ).le)
      (hE'_sh x k) (hB_sh x k)
    have hm2 := HasAllShellWeights.mul_single_center x.1 (hβ_nn x.1) zero_le_one
      (fun μ hμ => (hprof_B1_pos μ hμ).le) (fun μ hμ => (hprof_E0_pos μ hμ).le)
      (hB_sh x k) (hE_sh x k)
    simp only [one_mul, mul_one] at hm1 hm2
    intro lam hlam
    have hp1 : 0 ≤ prof_EB1' lam := by
      have := hprof_E'1_pos (lam + 1) (by linarith)
      have := hprof_B1_pos (lam + 1) (by linarith)
      dsimp only [prof_EB1']; positivity
    have hp2 : 0 ≤ prof_BE1 lam := by
      have := hprof_B1_pos (lam + 1) (by linarith)
      have := hprof_E0_pos (lam + 1) (by linarith)
      dsimp only [prof_BE1]; positivity
    exact ((hm1 lam hlam).sub (fun _ => hβ_nn x.1) hp1 hp2 (hm2 lam hlam)).conjTranspose
  have hTE_comm_bd : ∀ x₁ k₁ x₂ k₂,
      opNorm ((T_sk x₂ k₂)ᴴ * E_sk x₁ k₁ - E_sk x₁ k₁ * (T_sk x₂ k₂)ᴴ) ≤
        C_TE1 * β x₂.1 * Real.exp (-((1 / 2 : ℝ) * (siteDist x₁.1 x₂.1 : ℝ))) := by
    intro x₁ k₁ x₂ k₂
    have hc := opNorm_comm_shellWeights_sum_le
      (fun _ : Unit => x₂.1) (fun _ => β x₂.1) (fun _ : Unit => x₁.1) (fun _ => 1)
      (hprof_T1_pos 1 zero_lt_one).le (hprof_E0_pos 1 zero_lt_one).le zero_lt_one
      (fun _ => hβ_nn x₂.1) (fun _ => zero_le_one)
      (hTh_sh x₂ k₂ 1 zero_lt_one) (hE_sh x₁ k₁ 1 zero_lt_one)
    simp only [Fintype.sum_unique, mul_one] at hc
    rw [siteDist_symm x₂.1 x₁.1] at hc
    refine hc.trans (le_of_eq ?_)
    dsimp only [C_TE1]; ring
  have hv_nn : 0 ≤ A.normV :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCB1_nn : 0 ≤ C_B1 := by
    have := hprof_B1_pos 1 zero_lt_one; dsimp only [C_B1]; positivity
  have hCTE1_nn : 0 ≤ C_TE1 := by
    have := hprof_T1_pos 1 zero_lt_one; have := hprof_E0_pos 1 zero_lt_one
    dsimp only [C_TE1]; positivity
  have hkms_all : ∀ x k, E_sk x k * γ = γ * E'_sk x k := fun x k =>
    @dressedE_kms_intertwine _ _ _ hne_cfg _ _ _ hH hF_unit t μ₁ (U_sk x k)
  exact lem_8_3_var_from_T_bounds hd0 γ A.toMatrix hγ_psd hγ_tr1 hA_herm
    E_sk E'_sk B_sk T_sk (fun _ _ => rfl) hkms_all β hβ_nn
    hv_nn hc_eig_pos hCB1_nn hCTE1_nn hCβ_pos hβ_sq_sum hdressed_floor hB_norm hTE_comm_bd

end Lemma83

end ThermalTriviality
