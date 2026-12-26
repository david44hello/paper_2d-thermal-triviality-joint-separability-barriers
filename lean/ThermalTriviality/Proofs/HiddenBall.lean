-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.Duality
public import ThermalTriviality.Defs.Examples
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp

/-!
# Diagonal conjugation on a flag interval
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace ThermalTriviality
noncomputable section

section Diagonal
open scoped Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

def p3_diag (w : n → ℝ) : Matrix n n ℂ := diagonal fun i => (w i : ℂ)

lemma p3_diag_bound {w : n → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, w i ≤ L) : ‖p3_diag w‖ ≤ L := by
  rw [p3_diag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hL]
  intro i
  simpa only [Complex.norm_real, Real.norm_of_nonneg (hw i)] using h i

lemma p3_two_sided {A B : Matrix n n ℂ} (O : Matrix n n ℂ) {L : ℝ}
    (ha : ‖A‖ ≤ L) (hb : ‖B‖ ≤ L) :
    opNorm (A * O * B) ≤ L ^ 2 * opNorm O := by
  unfold opNorm
  calc
    _ ≤ ‖A * O‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ (‖A‖ * ‖O‖) * ‖B‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (L * ‖O‖) * L := by
      gcongr
      exact mul_nonneg ((norm_nonneg A).trans ha) (norm_nonneg O)
    _ = _ := by ring

/-- A factor constant along each nonzero entry of O cancels in both conjugations. -/
lemma p3_cancel (O : Matrix n n ℂ) (a u : n → ℝ) (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 < u i)
    (hc : ∀ i j, O i j ≠ 0 → u i = u j)
    {L : ℝ} (hL : 0 < L) (h₁ : ∀ i, a i ≤ L * u i) (h₂ : ∀ i, u i ≤ L * a i) :
    opNorm (p3_diag a * O * (p3_diag a)⁻¹) ≤ L ^ 2 * opNorm O ∧
      opNorm ((p3_diag a)⁻¹ * O * p3_diag a) ≤ L ^ 2 * opNorm O := by
  have hA : ‖p3_diag (fun i => a i / u i)‖ ≤ L :=
    p3_diag_bound hL.le (fun i => div_nonneg (ha i).le (hu i).le)
      (fun i => (div_le_iff₀ (hu i)).mpr (h₁ i))
  have hB : ‖p3_diag (fun i => u i / a i)‖ ≤ L :=
    p3_diag_bound hL.le (fun i => div_nonneg (hu i).le (ha i).le)
      (fun i => (div_le_iff₀ (ha i)).mpr (h₂ i))
  have hi : (p3_diag a)⁻¹ = p3_diag (fun i => (a i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [p3_diag, p3_diag, diagonal_mul_diagonal, ← diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ha i).ne', Complex.ofReal_one]
  rw [hi]
  constructor
  · refine le_trans (le_of_eq (congrArg opNorm ?_)) (p3_two_sided O hA hB)
    ext i j
    simp only [p3_diag, mul_diagonal, diagonal_mul, Complex.ofReal_div, Complex.ofReal_inv]
    by_cases h : O i j = 0
    · simp [h]
    · rw [hc i j h]
      have hne : (u j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu j).ne'
      field_simp
  · refine le_trans (le_of_eq (congrArg opNorm ?_)) (p3_two_sided O hB hA)
    ext i j
    simp only [p3_diag, mul_diagonal, diagonal_mul, Complex.ofReal_div, Complex.ofReal_inv]
    by_cases h : O i j = 0
    · simp [h]
    · rw [hc i j h]
      have hne : (u j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu j).ne'
      field_simp

lemma p3_compare (O : Matrix n n ℂ) (w u : n → ℝ) (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    (hc : ∀ i j, O i j ≠ 0 → u i = u j)
    {L : ℝ} (hL : 0 < L) (h₁ : ∀ i, w i ≤ L ^ 2 * u i) (h₂ : ∀ i, u i ≤ L ^ 2 * w i) :
    (p3_diag w).PosDef ∧
      opNorm (psdSqrt (p3_diag w) * O * (psdSqrt (p3_diag w))⁻¹) ≤ L ^ 2 * opNorm O ∧
      opNorm ((psdSqrt (p3_diag w))⁻¹ * O * psdSqrt (p3_diag w)) ≤ L ^ 2 * opNorm O := by
  have hpd : (p3_diag w).PosDef :=
    PosDef.diagonal fun i => Complex.zero_lt_real.mpr (hw i)
  have hsq : psdSqrt (p3_diag w) = p3_diag (fun i => Real.sqrt (w i)) := by
    have hps : (p3_diag fun i => Real.sqrt (w i)).PosSemidef :=
      PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
    rw [p1_sqrt hpd.posSemidef, CFC.sqrt_eq_iff _ _ hpd.posSemidef.nonneg hps.nonneg,
      p3_diag, p3_diag, diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i).le]
  rw [hsq]
  refine ⟨hpd, p3_cancel O _ (fun i => Real.sqrt (u i))
    (fun i => Real.sqrt_pos.mpr (hw i)) (fun i => Real.sqrt_pos.mpr (hu i))
    (fun i j h => congrArg Real.sqrt (hc i j h)) hL ?_ ?_⟩
  · intro i
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (hu i).le]
    exact ⟨by positivity, h₁ i⟩
  · intro i
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (hw i).le]
    exact ⟨by positivity, h₂ i⟩

end Diagonal

section Flags

variable {m : ℕ}

def p3_part (S : Finset (Fin m)) (a : Arm m × Arm m) : ℝ :=
  ∏ k ∈ S, qubitTilt (a.1.1 k) * qubitTilt (a.2.1 k)

lemma p3_pos (i : Fin 2) : 0 < qubitTilt i := by
  fin_cases i <;> exact Real.exp_pos _

lemma p3_part_pos (S : Finset (Fin m)) (a : Arm m × Arm m) : 0 < p3_part S a :=
  Finset.prod_pos fun _ _ => mul_pos (p3_pos _) (p3_pos _)

lemma p3_part_bounds (S : Finset (Fin m)) (a : Arm m × Arm m) :
    p3_part S a ≤ Real.exp S.card ∧ 1 ≤ Real.exp S.card * p3_part S a := by
  have hb (i j : Fin 2) :
      qubitTilt i * qubitTilt j ≤ Real.exp 1 ∧
        1 ≤ Real.exp 1 * (qubitTilt i * qubitTilt j) := by
    fin_cases i <;> fin_cases j <;>
      norm_num [qubitTilt, ← Real.exp_add, Real.exp_le_exp, Real.one_le_exp]
  have he : Real.exp S.card = ∏ _ ∈ S, Real.exp 1 := by
    rw [Finset.prod_const, ← Real.exp_nat_mul, mul_one]
  rw [he, p3_part, ← Finset.prod_mul_distrib]
  constructor
  · exact Finset.prod_le_prod₀ (fun _ _ => (mul_pos (p3_pos _) (p3_pos _)).le)
      (fun _ _ => (hb _ _).1)
  · exact Finset.one_le_prod₀ (fun _ _ => (hb _ _).2)

lemma p3_card (x : ℤ) (r : ℕ) :
    (Finset.univ.filter (fun j : Fin m => |(j.val : ℤ) - x| ≤ r)).card ≤ 2 * r + 1 := by
  have h : (Finset.univ.filter (fun j : Fin m => |(j.val : ℤ) - x| ≤ r)).card ≤
      (Finset.Icc (x - r) (x + r)).card := by
    apply Finset.card_le_card_of_injOn (fun j => (j.val : ℤ))
    · intro i hi
      have hi' := abs_le.mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr (by dsimp; omega)
    · intro i _ j _ hij
      exact Fin.ext (Int.ofNat_inj.mp hij)
  rw [Int.card_Icc] at h
  omega

lemma p3_weight (S : Finset (Fin m)) (a : Arm m × Arm m) :
    p3_part Finset.univ a ≤ Real.exp S.card * p3_part Sᶜ a ∧
      p3_part Sᶜ a ≤ Real.exp S.card * p3_part Finset.univ a := by
  have hw : p3_part Finset.univ a = p3_part S a * p3_part Sᶜ a :=
    (Finset.prod_mul_prod_compl S _).symm
  obtain ⟨h₁, h₂⟩ := p3_part_bounds S a
  rw [hw, ← mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_right h₁ (p3_part_pos _ _).le, ?_⟩
  exact le_mul_of_one_le_left (p3_part_pos _ _).le h₂

lemma p3_affine (a b w u K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ K)
    (h : w ≤ K * u) : a + b * w ≤ K * (a + b * u) := by
  rw [mul_add, mul_left_comm K b]
  exact add_le_add (le_mul_of_one_le_left ha hk) (mul_le_mul_of_nonneg_left h hb)

lemma p3_shape (Q : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ)
    (hQ : Q = 1 ∨ Q = flagTilt m ∨ Q = (1 / 2 : ℂ) • (1 + flagTilt m)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (∀ t : ℝ, 0 < t → 0 < a + b * t) ∧
      Q = p3_diag (fun i => a + b * p3_part Finset.univ i) := by
  rcases hQ with rfl | rfl | rfl
  · exact ⟨1, 0, zero_le_one, le_rfl, by simp, by simp [p3_diag]⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, by simp, by simp [p3_diag, p3_part,
      Finset.prod_mul_distrib, flagTilt]⟩
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun t ht => by positivity, ?_⟩
    rw [flagTilt, ← diagonal_one, diagonal_add, ← diagonal_smul, p3_diag]
    apply congrArg Matrix.diagonal
    funext i
    simp [p3_part, Finset.prod_mul_distrib]
    ring

end Flags

/-- Put flag j on each arm at horizontal coordinate j. Any operator supported in a
ball of radius r about horizontal coordinate x has the stated agreement outside
the interval. The register entries need no restriction. -/
theorem prop_B_1_iii_ball_proof (m : ℕ) (x : ℤ) (r : ℕ)
    (O : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ)
    (hO : ∀ p q, O p q ≠ 0 → ∀ k : Fin m, (r : ℤ) < |((k : ℕ) : ℤ) - x| →
      p.1.1 k = q.1.1 k ∧ p.2.1 k = q.2.1 k)
    (Q : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ)
    (hQ : Q = 1 ∨ Q = flagTilt m ∨ Q = (1 / 2 : ℂ) • (1 + flagTilt m)) :
    opNorm (psdSqrt Q * O * (psdSqrt Q)⁻¹) ≤ Real.exp (2 * (1 + r)) * opNorm O ∧
      opNorm ((psdSqrt Q)⁻¹ * O * psdSqrt Q) ≤ Real.exp (2 * (1 + r)) * opNorm O := by
  obtain ⟨a, b, ha, hb, hp, rfl⟩ := p3_shape Q hQ
  let S := Finset.univ.filter (fun k : Fin m => |(k.val : ℤ) - x| ≤ r)
  let L := Real.exp (1 + (r : ℝ))
  have hL : 0 < L := Real.exp_pos _
  have he : Real.exp (2 * (1 + (r : ℝ))) = L ^ 2 := by
    unfold L
    rw [two_mul, Real.exp_add, sq]
  have hle : Real.exp S.card ≤ L ^ 2 := by
    rw [← he, Real.exp_le_exp]
    have h : (S.card : ℝ) ≤ 2 * r + 1 := by exact_mod_cast p3_card (m := m) x r
    linarith
  have hk : 1 ≤ L ^ 2 := (Real.one_le_exp (Nat.cast_nonneg S.card)).trans hle
  rw [he]
  refine (p3_compare O _ (fun i => a + b * p3_part Sᶜ i)
    (fun i => hp _ (p3_part_pos _ i)) (fun i => hp _ (p3_part_pos _ i)) ?_ hL ?_ ?_).2
  · intro i j hij
    have ho : p3_part Sᶜ i = p3_part Sᶜ j := by
      refine Finset.prod_congr rfl ?_
      intro k hk'
      have hfar : (r : ℤ) < |(k.val : ℤ) - x| := by
        simpa [S] using hk'
      obtain ⟨h₁, h₂⟩ := hO i j hij k hfar
      rw [h₁, h₂]
    rw [ho]
  · intro i
    exact p3_affine _ _ _ _ _ ha hb hk ((p3_weight S i).1.trans
      (mul_le_mul_of_nonneg_right hle (p3_part_pos _ _).le))
  · intro i
    exact p3_affine _ _ _ _ _ ha hb hk ((p3_weight S i).2.trans
      (mul_le_mul_of_nonneg_right hle (p3_part_pos _ _).le))

end
end ThermalTriviality
