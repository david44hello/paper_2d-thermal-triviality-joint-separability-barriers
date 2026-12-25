-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Variational

/-!
# Consistency witnesses for Section 9 definitions

Constructs concrete, non-empty, finite-dimensional instances witnessing key definitions of
Section 9:
* A concrete `VariationalGeometry` with `p = 1`, `Unit` subsystems (`unitVarGeom`), plus a
  nontrivial `p = 2` qubit-collar geometry (`qubitVarGeom`) witnessing `TwoScaleSplit`,
  `LeafEnergySplit`, `SeparateFieldComparison`, `LabelledTrial`, `FlaggedLabelledTrial`,
  `HubLabelledTrial`, `SatisfiesPrefixP`, and `SatisfiesStrongPrefixP`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace ThermalTriviality

section VariationalConsistency

/-- Trivial 1-collar concrete `VariationalGeometry` on `Unit` spaces. -/
def unitVarGeom : VariationalGeometry where
  p := 1
  A_rest := Unit
  M := fun _ => Unit
  V_rest := Unit
  N := fun _ => Unit
  X_leaf := fun _ => Unit

/-- Nontrivial 2-collar qubit `VariationalGeometry` (`dim ≥ 2` on every collar/leaf factor). -/
def qubitVarGeom : VariationalGeometry where
  p := 2
  A_rest := Unit
  M := fun _ => Fin 2 × Fin 2
  V_rest := Unit
  N := fun _ => Fin 2 × Fin 2
  X_leaf := fun _ => Fin 2 × Fin 2

/-- Concrete nontrivial `TwoScaleSplit` on `qubitVarGeom` with qubit near and far parts. -/
def qubitTwoScaleSplit : TwoScaleSplit qubitVarGeom where
  P := fun _ => Fin 2
  Mfar := fun _ => Fin 2
  Q := fun _ => Fin 2
  Nfar := fun _ => Fin 2
  Cnear := fun _ => Fin 2
  Ffar := fun _ => Fin 2
  eqM := fun _ => Equiv.refl _
  eqN := fun _ => Equiv.refl _
  eqX := fun _ => Equiv.refl _
  h := 1
  n_sites := 1
  C₁ := 3
  J_loc := 1
  hh := le_rfl
  hn := le_rfl
  hC₁ := by norm_num
  hJloc := zero_lt_one
  near_dim_bound := fun _ => by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    simp only [Fintype.card_fin, Nat.cast_ofNat, one_pow, mul_one]
    linarith
  far_dim_bound := fun _ => by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one]
    linarith

/-- Zero leaf Hamiltonians satisfy `LeafEnergySplit` on `qubitTwoScaleSplit`. -/
theorem qubitTwoScaleSplit_leafEnergySplit_zero :
    LeafEnergySplit qubitTwoScaleSplit (fun _ => 0) := by
  intro i
  refine ⟨0, 0, isHermitian_zero, isHermitian_zero, ?_, ?_, ?_⟩
  · have h0 : opNorm (0 : Matrix (qubitVarGeom.X_leaf i × qubitVarGeom.B i)
        (qubitVarGeom.X_leaf i × qubitVarGeom.B i) ℂ) = 0 := norm_zero
    rw [h0]; simp [qubitTwoScaleSplit]
  · have h0 : opNorm (0 : Matrix (qubitTwoScaleSplit.Ffar i × qubitTwoScaleSplit.Mfar i ×
        qubitTwoScaleSplit.Nfar i) (qubitTwoScaleSplit.Ffar i × qubitTwoScaleSplit.Mfar i ×
        qubitTwoScaleSplit.Nfar i) ℂ) = 0 := norm_zero
    rw [h0]; simp [qubitTwoScaleSplit]
  · intro x y
    simp [TwoScaleSplit.leafToSplit]

/-- `SeparateFieldComparison` holds on the nontrivial 2-collar qubit geometry `qubitVarGeom`
for `H_A^+ = H_A^- = 0` and `δ₀ = 0`. -/
theorem qubitVarGeom_separateFieldComparison :
    SeparateFieldComparison qubitVarGeom 0 0 0 := by
  intro Y _
  simp

/-- Maximally mixed state `(|α|⁻¹) • 1` on any nonempty finite Hilbert space `α`. -/
noncomputable def maxMixState (α : Type) [Fintype α] [DecidableEq α] : Matrix α α ℂ :=
  ((((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ)) • (1 : Matrix α α ℂ)

theorem maxMixState_isState (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    IsState (maxMixState α) := by
  refine ⟨PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)), ?_⟩
  unfold maxMixState
  rw [trace_smul, trace_one, smul_eq_mul]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

/-- Nontrivial 2-collar qubit `LabelledTrial` on `qubitVarGeom` with binary labels `Fin 2` per
collar (4 label tuples, uniform probability `1/4`) and maximally mixed branches. -/
noncomputable def qubitLabelledTrial : LabelledTrial qubitVarGeom where
  Label := fun _ => Fin 2
  prob := fun _ => 1 / 4
  prob_nonneg := fun _ => by norm_num
  prob_sum_one := by
    have hc : Fintype.card (∀ _ : Fin qubitVarGeom.p, Fin 2) = 4 := by
      simp only [qubitVarGeom]; decide
    rw [Finset.sum_const, Finset.card_univ, hc]; norm_num
  branch := fun _ => maxMixState (qubitVarGeom.A × qubitVarGeom.V × qubitVarGeom.X)
  branch_state := fun _ => maxMixState_isState _

/-- Nontrivial 2-collar qubit `FlaggedLabelledTrial` on `qubitVarGeom` with flag success
probability `q = 1 / 2` (strictly in `(0, 1)`). -/
noncomputable def qubitFlaggedTrial : FlaggedLabelledTrial qubitVarGeom where
  Label := fun _ => Fin 2
  jointProb := fun _ _ => 1 / 8
  jointProb_nonneg := fun _ _ => by norm_num
  jointProb_sum_one := by
    have hc : Fintype.card (∀ _ : Fin qubitVarGeom.p, Fin 2) = 4 := by
      simp only [qubitVarGeom]; decide
    simp only [Finset.sum_const, Finset.card_univ, hc]
    norm_num
  branch := fun _ _ => maxMixState (qubitVarGeom.A × qubitVarGeom.V × qubitVarGeom.X)
  branch_state := fun _ _ => maxMixState_isState _

theorem qubitFlaggedTrial_flagProb : qubitFlaggedTrial.flagProb = 1 / 2 := by
  have hc : Fintype.card (∀ _ : Fin qubitVarGeom.p, Fin 2) = 4 := by
    simp only [qubitVarGeom]; decide
  unfold FlaggedLabelledTrial.flagProb
  change (∑ _ : ∀ _ : Fin qubitVarGeom.p, Fin 2, (1 / 8 : ℝ)) = 1 / 2
  rw [Finset.sum_const, Finset.card_univ, hc]; norm_num

/-- Nontrivial 2-collar qubit `HubLabelledTrial` on `qubitVarGeom` with binary labels `Fin 2` per
collar and maximally mixed `AV` branches. -/
noncomputable def qubitHubTrial : HubLabelledTrial qubitVarGeom where
  Label := fun _ => Fin 2
  prob := fun _ => 1 / 4
  prob_nonneg := fun _ => by norm_num
  prob_sum_one := by
    have hc : Fintype.card (∀ _ : Fin qubitVarGeom.p, Fin 2) = 4 := by
      simp only [qubitVarGeom]; decide
    rw [Finset.sum_const, Finset.card_univ, hc]; norm_num
  branchAV := fun _ => maxMixState (qubitVarGeom.A × qubitVarGeom.V)
  branchAV_state := fun _ => maxMixState_isState _

/-- The identity matrix on `unitVarGeom.A × unitVarGeom.V × unitVarGeom.X` is a valid state. -/
theorem unitVarGeom_isState_one :
    IsState (1 : Matrix (unitVarGeom.A × unitVarGeom.V × unitVarGeom.X)
                        (unitVarGeom.A × unitVarGeom.V × unitVarGeom.X) ℂ) := by
  refine ⟨PosSemidef.one, ?_⟩
  rw [trace_one]
  have h1 : Fintype.card (unitVarGeom.A × unitVarGeom.V × unitVarGeom.X) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨(((), fun _ => ()), ((), fun _ => ()), fun _ => ()), fun z => ?_⟩
    rcases z with ⟨⟨⟨⟩, f1⟩, ⟨⟨⟩, f2⟩, f3⟩
    exact Prod.ext (Prod.ext rfl (funext fun _ => rfl))
      (Prod.ext (Prod.ext rfl (funext fun _ => rfl)) (funext fun _ => rfl))
  rw [h1]
  norm_num

/-- `SeparateFieldComparison` is jointly satisfied for `H_A^+ = H_A^- = 0` with `δ₀ = 0`. -/
theorem unitVarGeom_separateFieldComparison :
    SeparateFieldComparison unitVarGeom 0 0 0 := by
  intro Y _
  simp

/-- A concrete `LabelledTrial` on `unitVarGeom` with 1 label, satisfying both `(P)` and `(P')`. -/
def unitLabelledTrial : LabelledTrial unitVarGeom where
  Label := fun _ => Unit
  prob := fun _ => 1
  prob_nonneg := fun _ => zero_le_one
  prob_sum_one := by simp
  branch := fun _ => 1
  branch_state := fun _ => unitVarGeom_isState_one

/-- A concrete `FlaggedLabelledTrial` on `unitVarGeom` with flag probability `1`. -/
def unitFlaggedTrial : FlaggedLabelledTrial unitVarGeom where
  Label := fun _ => Unit
  jointProb := fun _ s => if s = 1 then 1 else 0
  jointProb_nonneg := fun _ s => by split_ifs <;> norm_num
  jointProb_sum_one := by simp
  branch := fun _ _ => 1
  branch_state := fun _ _ => unitVarGeom_isState_one

/-- A concrete `HubLabelledTrial` on `unitVarGeom`. -/
def unitHubTrial : HubLabelledTrial unitVarGeom where
  Label := fun _ => Unit
  prob := fun _ => 1
  prob_nonneg := fun _ => zero_le_one
  prob_sum_one := by simp
  branchAV := fun _ => 1
  branchAV_state := fun _ => by
    refine ⟨PosSemidef.one, ?_⟩
    rw [trace_one]
    have h1 : Fintype.card (unitVarGeom.A × unitVarGeom.V) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨(((), fun _ => ()), ((), fun _ => ())), fun z => ?_⟩
      rcases z with ⟨⟨⟨⟩, f1⟩, ⟨⟨⟩, f2⟩⟩
      exact Prod.ext (Prod.ext rfl (funext fun _ => rfl)) (Prod.ext rfl (funext fun _ => rfl))
    rw [h1]; norm_num

theorem unitLabelledTrial_prefixP : unitLabelledTrial.SatisfiesPrefixP := by
  intro i u _
  ext x y
  rcases x with ⟨⟨⟩, ⟨⟩⟩
  rcases y with ⟨⟨⟩, ⟨⟩⟩
  simp only [LabelledTrial.prefixBUnnorm, LabelledTrial.prefixBProdUnnorm, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · show (((1 : ℝ) : ℂ) • unitVarGeom.traceAVToB i (unitLabelledTrial.branchAV l)) ((), ()) ((), ()) =
      (((1 : ℝ) : ℂ) • (unitVarGeom.traceToM i (unitLabelledTrial.alpha l) ⊗ₖ
        unitVarGeom.traceToN i (unitLabelledTrial.beta l))) ((), ()) ((), ())
    simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, Complex.ofReal_one, one_mul,
      VariationalGeometry.traceAVToB, VariationalGeometry.traceToM,
      VariationalGeometry.traceToN, LabelledTrial.branchAV, LabelledTrial.alpha,
      LabelledTrial.beta, partialTraceLeft, partialTraceRight, assocMatrix, unitLabelledTrial,
      Matrix.one_apply_eq]
    have hA : Fintype.card unitVarGeom.A = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨((), fun _ => ()), fun ⟨⟨⟩, f⟩ => Prod.ext rfl (funext fun _ => rfl)⟩
    have hV : Fintype.card unitVarGeom.V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨((), fun _ => ()), fun ⟨⟨⟩, f⟩ => Prod.ext rfl (funext fun _ => rfl)⟩
    have hX : Fintype.card unitVarGeom.X = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨fun _ => (), fun _ => funext fun _ => rfl⟩
    have hM : Fintype.card (∀ j : {j : Fin unitVarGeom.p // j ≠ i}, unitVarGeom.M j) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨fun _ => (), fun _ => funext fun _ => rfl⟩
    have hN : Fintype.card (∀ j : {j : Fin unitVarGeom.p // j ≠ i}, unitVarGeom.N j) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨fun _ => (), fun _ => funext fun _ => rfl⟩
    have hAr : Fintype.card unitVarGeom.A_rest = 1 := Fintype.card_eq_one_iff.mpr ⟨(), fun _ => rfl⟩
    have hVr : Fintype.card unitVarGeom.V_rest = 1 := Fintype.card_eq_one_iff.mpr ⟨(), fun _ => rfl⟩
    simp only [Finset.sum_const, Finset.card_univ, hA, hV, hX, hM, hN, hAr, hVr, one_nsmul, mul_one]
  · rfl

theorem unitLabelledTrial_strongPrefixP : unitLabelledTrial.SatisfiesStrongPrefixP := by
  intro i u _
  ext x y
  rcases x with ⟨⟨⟩, ⟨⟨⟩, fv⟩⟩
  rcases y with ⟨⟨⟩, ⟨⟨⟩, fv'⟩⟩
  have hfv : fv = fv' := funext fun j => by cases fv j; cases fv' j; rfl
  subst hfv
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · show (((1 : ℝ) : ℂ) • unitVarGeom.traceAVToMV i (unitLabelledTrial.branchAV l)) ((), ((), fv)) ((), ((), fv)) =
      (((1 : ℝ) : ℂ) • (unitVarGeom.traceToM i (unitLabelledTrial.alpha l) ⊗ₖ
        unitLabelledTrial.beta l)) ((), ((), fv)) ((), ((), fv))
    simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, Complex.ofReal_one, one_mul,
      VariationalGeometry.traceAVToMV, VariationalGeometry.traceToM,
      LabelledTrial.branchAV, LabelledTrial.alpha, LabelledTrial.beta,
      partialTraceLeft, partialTraceRight, assocMatrix, unitLabelledTrial,
      Matrix.one_apply_eq]
    have hA : Fintype.card unitVarGeom.A = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨((), fun _ => ()), fun ⟨⟨⟩, f⟩ => Prod.ext rfl (funext fun _ => rfl)⟩
    have hV : Fintype.card unitVarGeom.V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨((), fun _ => ()), fun ⟨⟨⟩, f⟩ => Prod.ext rfl (funext fun _ => rfl)⟩
    have hX : Fintype.card unitVarGeom.X = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨fun _ => (), fun _ => funext fun _ => rfl⟩
    have hM : Fintype.card (∀ j : {j : Fin unitVarGeom.p // j ≠ i}, unitVarGeom.M j) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨fun _ => (), fun _ => funext fun _ => rfl⟩
    have hAr : Fintype.card unitVarGeom.A_rest = 1 := Fintype.card_eq_one_iff.mpr ⟨(), fun _ => rfl⟩
    simp only [Finset.sum_const, Finset.card_univ, hA, hV, hX, hM, hAr, one_nsmul, mul_one]
  · rfl

end VariationalConsistency

end ThermalTriviality
