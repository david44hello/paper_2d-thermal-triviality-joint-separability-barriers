-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Variational
public import ThermalTriviality.Defs.LatticeTheoremD

/-!
# Consistency witnesses for Section 8 and Section 9 definitions

Constructs concrete, non-empty, finite-dimensional instances witnessing key definitions of
Sections 8 and 9:
* A concrete `VariationalGeometry` with `p = 1`, `Unit` subsystems (`unitVarGeom`), plus a
  nontrivial `p = 2` qubit-collar geometry (`qubitVarGeom`) witnessing `TwoScaleSplit`,
  `LeafEnergySplit`, `SeparateFieldComparison`, `LabelledTrial`, `FlaggedLabelledTrial`,
  `HubLabelledTrial`, `SatisfiesPrefixP`, and `SatisfiesStrongPrefixP`.
* A concrete `SiteBasis 2` (the 4 Pauli matrices `I, X, Y, Z`) with full proof of Hermiticity
  and normalized-trace orthonormality.
* Concrete two-site lattice `LocalHamiltonian` (`H = 0`) and `ArmGeometry` (`twoArmGeom`) with
  enlarged regions `Uplus` satisfying `IsOrdinary`.
* Machine-checked base-regime witness `goiLocalityInputs_consistent_zeroStrength_zeroFactors`
  for `GoILocalityInputs 2 2 1 1 1 0 0` (covering all finite lattices `Λ ⊆ ℤ²`, all zero-strength
  Hamiltonians, and zero line-evolution factors).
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

section LatticeConsistency

/-- The standard Pauli matrices `I, σ_x, σ_y, σ_z` as a concrete `SiteBasis 2`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- Concrete `SiteBasis 2` given by the Pauli matrices `I, X, Y, Z`. -/
def pauliSiteBasis : SiteBasis 2 where
  hd := le_rfl
  elem := pauliMat
  elem_zero := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliMat]
  elem_herm := by
    intro a
    fin_cases a <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [pauliMat, conjTranspose_apply]
  orthonormal := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliMat, trace, diag, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring

/-- A concrete two-site lattice in `ℤ^2` at distance `2`, with zero Hamiltonian and 2 arms. -/
def siteZero : Site 2 := fun _ => 0
def siteTwo : Site 2 := fun k => if k = 0 then 2 else 0

theorem siteZero_ne_siteTwo : siteZero ≠ siteTwo := by
  intro h
  have := congrFun h 0
  simp [siteZero, siteTwo] at this

def twoSiteLambda : Finset (Site 2) :=
  {siteZero, siteTwo}

def zeroLocalHam : LocalHamiltonian (d := 2) twoSiteLambda where
  range := 1
  strength := 1
  strength_nonneg := zero_le_one
  maxDegree := 0
  numTerms := 0
  supp := Fin.elim0
  supp_sub := fun k => Fin.elim0 k
  supp_diam := fun k => Fin.elim0 k
  degree_bound := fun _ _ => by simp
  term := Fin.elim0
  term_herm := fun k => Fin.elim0 k
  term_supp := fun k => Fin.elim0 k
  term_norm := fun k => Fin.elim0 k

def twoArmGeom : ArmGeometry twoSiteLambda 2 where
  U := fun i => if i = 0 then {siteZero} else {siteTwo}
  Uplus := fun i => if i = 0 then {siteZero} else {siteTwo}
  K := fun i => if i = 0 then {siteZero} else {siteTwo}
  U_sub_plus := fun _ => subset_rfl
  Uplus_sub := by
    intro i
    fin_cases i <;> simp [twoSiteLambda]
  K_sub := fun _ => subset_rfl
  K_nonempty := by
    intro i
    fin_cases i <;> simp
  Uplus_disj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [siteZero_ne_siteTwo]
    · simp [siteZero_ne_siteTwo.symm]
    · exact absurd rfl hij
  g := 2
  hg := by norm_num

theorem twoArmGeom_isOrdinary : twoArmGeom.IsOrdinary 1 := by
  have hdist02 : siteDist siteZero siteTwo = 2 := by
    simp [siteDist, Fin.sum_univ_two, siteZero, siteTwo]
  have hdist20 : siteDist siteTwo siteZero = 2 := by
    simp [siteDist, Fin.sum_univ_two, siteZero, siteTwo]
  have hsep : ∀ i j : Fin 2, i ≠ j → ∀ x ∈ twoArmGeom.U i, ∀ y ∈ twoArmGeom.U j,
      twoArmGeom.g ≤ (siteDist x y : ℝ) := by
    intro i j hij x hx y hy
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change x ∈ ({siteZero} : Finset (Site 2)) at hx
      change y ∈ ({siteTwo} : Finset (Site 2)) at hy
      rw [Finset.mem_singleton] at hx hy; subst hx; subst hy
      simp [twoArmGeom, hdist02]
    · change x ∈ ({siteTwo} : Finset (Site 2)) at hx
      change y ∈ ({siteZero} : Finset (Site 2)) at hy
      rw [Finset.mem_singleton] at hx hy; subst hx; subst hy
      simp [twoArmGeom, hdist20]
    · exact absurd rfl hij
  refine ⟨hsep, ?_, ?_, ?_⟩
  · intro i x hx hdx
    fin_cases i
    · simp only [twoSiteLambda, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [twoArmGeom]
      · exfalso
        change (distToSet siteTwo (twoArmGeom.K 0) : ℝ) ≤ twoArmGeom.g / 8 at hdx
        have : distToSet siteTwo (twoArmGeom.K 0) = 2 := by
          simp [distToSet, twoArmGeom, hdist20]
        rw [this] at hdx
        norm_num [twoArmGeom] at hdx
    · simp only [twoSiteLambda, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exfalso
        change (distToSet siteZero (twoArmGeom.K 1) : ℝ) ≤ twoArmGeom.g / 8 at hdx
        have : distToSet siteZero (twoArmGeom.K 1) = 2 := by
          simp [distToSet, twoArmGeom, hdist02]
        rw [this] at hdx
        norm_num [twoArmGeom] at hdx
      · simp [twoArmGeom]
  · intro i j hij x hx y hy
    have h := hsep i j hij x hx y hy
    linarith [twoArmGeom.hg]
  · have hcard : twoSiteLambda.card ≤ 2 := by
      simp [twoSiteLambda, Finset.card_pair siteZero_ne_siteTwo]
    have hlog : Real.log (twoSiteLambda.card : ℝ) ≤ Real.log 2 := by
      by_cases h0 : twoSiteLambda.card = 0
      · simp [h0]; exact Real.log_nonneg (by norm_num)
      · exact Real.log_le_log (by positivity) (by exact_mod_cast hcard)
    have h2 : Real.log 2 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    simp only [twoArmGeom, one_mul]
    linarith

/-! ### Machine-checked consistency witness of `GoILocalityInputs` -/

private lemma opNorm_nonneg_aux {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m n ℂ) : 0 ≤ opNorm X :=
  norm_nonneg X

private lemma opNorm_zero_aux {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : opNorm (0 : Matrix m n ℂ) = 0 :=
  norm_zero

private lemma traceNorm_nonneg_aux {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : 0 ≤ traceNorm X :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma traceNorm_zero_aux {n : Type*} [Fintype n] [DecidableEq n] :
    traceNorm (0 : Matrix n n ℂ) = 0 := by
  unfold traceNorm
  apply Finset.sum_eq_zero
  intro i _
  have h : (isHermitian_conjTranspose_mul_self (0 : Matrix n n ℂ)).eigenvalues i = 0 := by
    have h1 := (isHermitian_conjTranspose_mul_self (0 : Matrix n n ℂ)).eigenvalues_eq i
    simpa using h1
  rw [h, Real.sqrt_zero]

private lemma localHam_total_zero_of_strength_le_zero {D d : ℕ} {Λ : Finset (Site D)}
    (H : LocalHamiltonian (d := d) Λ) (hJ : H.strength ≤ 0) : H.total = 0 := by
  unfold LocalHamiltonian.total
  apply Finset.sum_eq_zero
  intro k _
  have hnorm : opNorm (H.term k) ≤ 0 := (H.term_norm k).trans hJ
  have h0 : opNorm (H.term k) = 0 := le_antisymm hnorm (opNorm_nonneg_aux _)
  exact norm_eq_zero.mp h0

private lemma hasShellWeights_zero_of_weights_nonneg {D d : ℕ} {Λ : Finset (Site D)}
    {J : Type*} [Fintype J] (centers : J → Site D) (weights : J → ℝ)
    (hw : ∀ j, 0 ≤ weights j) {C' lam' : ℝ} (hC' : 0 < C') :
    HasShellWeights centers weights C' lam' (0 : Matrix (Config Λ d) (Config Λ d) ℂ) := by
  refine ⟨0, fun _ _ => 0, by simp, ?_, ?_⟩
  · intro j r
    exact ⟨0, fun p q => by simp⟩
  · intro j r
    rw [opNorm_zero_aux]
    exact mul_nonneg (mul_nonneg hC'.le (hw j)) (Real.exp_nonneg _)

private lemma weights_nonneg_of_hasShellWeights {D d : ℕ} {Λ : Finset (Site D)}
    {J : Type*} [Fintype J] {centers : J → Site D} {weights : J → ℝ} {C lam : ℝ}
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hC : 0 < C) (hX : HasShellWeights centers weights C lam X) :
    ∀ j, 0 ≤ weights j := by
  rcases hX with ⟨R, shell, _, _, hbd⟩
  intro j
  have h1 := (opNorm_nonneg_aux (shell j ⟨0, Nat.zero_lt_succ R⟩)).trans
    (hbd j ⟨0, Nat.zero_lt_succ R⟩)
  simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
  exact nonneg_of_mul_nonneg_right h1 hC

private lemma spectralMult_zero_id {n : Type*} [Fintype n] [DecidableEq n]
    (h0 : (0 : Matrix n n ℂ).IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 1) (X : Matrix n n ℂ) :
    spectralMult h0 f X = X := by
  unfold spectralMult
  dsimp only
  have heig : ∀ a : n, h0.eigenvalues a = 0 := by
    intro a
    have h := h0.eigenvalues_eq a
    simp at h
    exact h
  have hmat : (Matrix.of fun a b =>
      ((f (h0.eigenvalues a - h0.eigenvalues b) : ℝ) : ℂ) *
        ((h0.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X * (h0.eigenvectorUnitary : Matrix n n ℂ)) a b) =
      (h0.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X * (h0.eigenvectorUnitary : Matrix n n ℂ) := by
    ext a b
    simp [heig, hf0]
  rw [hmat]
  have hU1 : (h0.eigenvectorUnitary : Matrix n n ℂ) * (h0.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self h0.eigenvectorUnitary
  calc (h0.eigenvectorUnitary : Matrix n n ℂ) *
        ((h0.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X * (h0.eigenvectorUnitary : Matrix n n ℂ)) *
        (h0.eigenvectorUnitary : Matrix n n ℂ)ᴴ
      = ((h0.eigenvectorUnitary : Matrix n n ℂ) * (h0.eigenvectorUnitary : Matrix n n ℂ)ᴴ) * X *
        ((h0.eigenvectorUnitary : Matrix n n ℂ) * (h0.eigenvectorUnitary : Matrix n n ℂ)ᴴ) := by
          simp [Matrix.mul_assoc]
    _ = X := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

private lemma mem_sepConeP_one_of_posSemidef {α : Fin 1 → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ρ : Matrix (∀ i : Fin 1, α i) (∀ i : Fin 1, α i) ℂ) (hρ : ρ.PosSemidef) :
    ρ ∈ SepConeP α := by
  apply AddSubmonoid.subset_closure
  let e : (∀ i : Fin 1, α i) ≃ α 0 :=
    { toFun := fun f => f 0
      invFun := fun a i => Fin.eq_zero i ▸ a
      left_inv := fun f => funext fun i => by
        have hi : i = 0 := Fin.eq_zero i
        subst hi; rfl
      right_inv := fun _ => rfl }
  refine ⟨fun i => (Fin.eq_zero i) ▸ (fun a b => ρ (e.symm a) (e.symm b)), ?_, ?_⟩
  · intro i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    change (Matrix.submatrix ρ e.symm e.symm).PosSemidef
    exact hρ.submatrix e.symm
  · ext x y
    simp only [kronPi, Fin.prod_univ_one]
    have hx : e.symm (x 0) = x := e.symm_apply_apply x
    have hy : e.symm (y 0) = y := e.symm_apply_apply y
    change ρ x y = ρ (e.symm (x 0)) (e.symm (y 0))
    rw [hx, hy]

private lemma posSemidef_sum_aux {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_vecMulVec_self_star_aux {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → ℂ) : (vecMulVec v (star v)).PosSemidef := by
  have heq : vecMulVec v (star v) =
      ((Matrix.replicateCol Unit v)ᴴ)ᴴ * (Matrix.replicateCol Unit v)ᴴ := by
    ext i j
    simp [vecMulVec_apply, Matrix.mul_apply, Matrix.replicateCol, conjTranspose_apply]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma doubledArmMarginal_posSemidef {D d p : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (Ψ : Matrix (Config Λ d) (Config Λ d) ℂ) :
    (doubledArmMarginal geom Ψ).PosSemidef := by
  let liftP (envP : Config geom.envSites d)
      (z : ∀ i : Fin p, Config (geom.U i) d × Config (geom.U i) d) : Config Λ d :=
    fun v =>
      if h : ∃ i : Fin p, v.1 ∈ geom.U i then
        let i := Classical.choose h
        (z i).1 ⟨v.1, Classical.choose_spec h⟩
      else envP ⟨v.1, Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩
  let liftR (envR : Config geom.envSites d)
      (z : ∀ i : Fin p, Config (geom.U i) d × Config (geom.U i) d) : Config Λ d :=
    fun v =>
      if h : ∃ i : Fin p, v.1 ∈ geom.U i then
        let i := Classical.choose h
        (z i).2 ⟨v.1, Classical.choose_spec h⟩
      else envR ⟨v.1, Finset.mem_filter.mpr ⟨v.2, fun i hi => h ⟨i, hi⟩⟩⟩
  have heq : doubledArmMarginal geom Ψ =
      ∑ envP : Config geom.envSites d, ∑ envR : Config geom.envSites d,
        vecMulVec (fun z => Ψ (liftP envP z) (liftR envR z))
          (star (fun z => Ψ (liftP envP z) (liftR envR z))) := by
    ext x y
    simp [doubledArmMarginal, liftP, liftR, vecMulVec_apply, Matrix.sum_apply]
  rw [heq]
  exact posSemidef_sum_aux _ _ fun envP _ =>
    posSemidef_sum_aux _ _ fun envR _ =>
      posSemidef_vecMulVec_self_star_aux _

/-- Base-regime machine-checked consistency of `GoILocalityInputs` at
`(D = 2, d = 2, p = 1, R_H = 1, maxDeg = 1, m_max = 0, J_H = 0)`: covers ALL finite lattices
`Λ ⊆ ℤ²`, all zero-strength Hamiltonians, and zero line-evolution factors (`M = 1`). -/
theorem goiLocalityInputs_consistent_zeroStrength_zeroFactors :
    GoILocalityInputs 2 2 1 1 1 0 0 where
  lr_realtime_ball := by
    intro lam hlam
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro Λ H _ hJ _ x r O s hO
    have hH0 := localHam_total_zero_of_strength_le_zero H hJ
    rw [hH0, smul_zero, smul_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
    refine ⟨r, fun _ k => if k.val = r then O else 0, ?_, ?_, ?_⟩
    · simp only [Fintype.sum_unique]
      rw [Finset.sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
      · simp
      · intro b _ hb
        have : b.val ≠ r := fun h => hb (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro _ k
      by_cases hk : k.val = r
      · simp [hk, hO]
      · simp only [hk, ↓reduceIte]; exact ⟨0, fun p q => by simp⟩
    · intro _ k
      by_cases hk : k.val = r
      · simp only [hk, ↓reduceIte]
        have hexp : Real.exp (|s| + lam * (r : ℝ)) * Real.exp (-(lam * (r : ℝ))) =
            Real.exp |s| := by
          rw [← Real.exp_add]; congr 1; ring
        have hpoly : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ 2 := by
          have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          nlinarith
        calc opNorm O = 1 * opNorm O := (one_mul _).symm
          _ ≤ ((1 + (r : ℝ)) ^ 2 * Real.exp |s|) * opNorm O :=
              mul_le_mul_of_nonneg_right
                (by nlinarith [Real.one_le_exp (abs_nonneg s)])
                (opNorm_nonneg_aux O)
          _ = 1 * (1 + (r : ℝ)) ^ 2 * Real.exp (1 * |s| + lam * (r : ℝ)) * opNorm O *
                Real.exp (-(lam * (r : ℝ))) := by
              rw [one_mul, one_mul, ← hexp]; ring
      · simp only [hk, ↓reduceIte, opNorm_zero_aux]
        have := opNorm_nonneg_aux O
        positivity
  lem_3_2_conj := by
    intro L_max J_max genProfile inputProfile _ _ hin
    refine ⟨1, inputProfile, zero_lt_one, hin, ?_⟩
    intro Λ geom J _ centers weights X M hM
    rcases hM with ⟨m, hm0, gens, _, rfl⟩
    have hm : m = 0 := Nat.le_zero.mp hm0
    subst hm
    have hM1 : (List.ofFn fun r : Fin 0 => NormedSpace.exp (gens r)).prod = 1 := by simp
    rw [hM1]
    refine ⟨⟨isUnit_one, fun x r O _ => ?_⟩, fun hX => by simpa using hX⟩
    have hexp : 1 ≤ Real.exp (1 * (1 + (r : ℝ))) := Real.one_le_exp (by positivity)
    have hbd : opNorm O ≤ Real.exp (1 * (1 + (r : ℝ))) * opNorm O := by
      simpa using mul_le_mul_of_nonneg_right hexp (opNorm_nonneg_aux O)
    exact ⟨by simpa using hbd, by simpa using hbd⟩

end LatticeConsistency

end ThermalTriviality
