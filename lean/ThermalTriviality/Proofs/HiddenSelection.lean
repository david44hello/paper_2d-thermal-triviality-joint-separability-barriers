-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Proofs.HiddenEntries
public import ThermalTriviality.Proofs.HiddenSigns

/-!
# Choosing signs for three families of matrix elements
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace ThermalTriviality
noncomputable section

section
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Both operator tests and all product tests see the same collection of signs.
Partial transposition only changes the labelling of the coefficients. -/
lemma p2_select (S : Finset (EuclideanSpace ℂ (n × n))) (T : Finset (EuclideanSpace ℂ n))
    (hs : ∀ x ∈ S, ‖x‖ = 1) (ht : ∀ x ∈ T, ‖x‖ = 1) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hsmall : 2 * (S.card : ℝ) ^ 2 * (4 * Real.exp (-(u ^ 2) / 8)) +
        (T.card : ℝ) ^ 4 * (4 * Real.exp (-(v ^ 2) / 8)) < 1) :
    ∃ b : (n × n) × (n × n) → Bool,
      (∀ x ∈ S, ∀ y ∈ S, ‖star (⇑x) ⬝ᵥ (p2_signMat b *ᵥ ⇑y)‖ ≤ u) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖star (⇑x) ⬝ᵥ (partialTranspose₂ (p2_signMat b) *ᵥ ⇑y)‖ ≤ u) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ∀ w ∈ T, ‖prodElem (p2_signMat b) x y z w‖ ≤ v) := by
  let I := (n × n) × (n × n)
  let A := (↥S × ↥S) ⊕ (↥S × ↥S) ⊕ ((↥T × ↥T) × (↥T × ↥T))
  let c : A → I → ℂ := Sum.elim
    (fun xy => p2_coeff xy.1.val xy.2.val)
    (Sum.elim (fun xy i => p2_coeff xy.1.val xy.2.val (p2_flip n i))
      (fun xy => p2_coeff (prodVec xy.1.1.val xy.1.2.val)
        (prodVec xy.2.1.val xy.2.2.val)))
  let t : A → ℝ := Sum.elim (fun _ => u) (Sum.elim (fun _ => u) (fun _ => v))
  have hs' (x : ↥S) := p2_UnitVec_of_norm x.val (hs _ x.property)
  have ht' (x : ↥T) := p2_UnitVec_of_norm x.val (ht _ x.property)
  have hc : ∀ a, ∑ i, Complex.normSq (c a i) ≤ 1 := by
    rintro (⟨x,y⟩ | ⟨x,y⟩ | ⟨⟨x,y⟩,⟨z,w⟩⟩)
    · exact (p2_coeff_unit (hs' x) (hs' y)).le
    · refine le_of_eq ((Fintype.sum_equiv (p2_flip n) _
        (fun i => Complex.normSq (p2_coeff x.val y.val i)) fun _ => rfl).trans ?_)
      exact p2_coeff_unit (hs' x) (hs' y)
    · exact (p2_coeff_unit (p2_prod_unit (ht' x) (ht' y))
        (p2_prod_unit (ht' z) (ht' w))).le
  have hpos : ∀ a, 0 < t a := by
    rintro (_ | _ | _)
    · exact hu
    · exact hu
    · exact hv
  have hsum : ∑ a, 4 * Real.exp (-(t a ^ 2) / 8) < 1 := by
    simp only [A, Fintype.sum_sum_type, t, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_mul]
    linarith only [hsmall]
  obtain ⟨b, hb⟩ := p2_signs c t hc hpos hsum
  refine ⟨b, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [p2_entry]
    exact hb (.inl (⟨x,hx⟩, ⟨y,hy⟩))
  · intro x hx y hy
    rw [p2_entry_pt]
    exact hb (.inr (.inl (⟨x,hx⟩, ⟨y,hy⟩)))
  · intro x hx y hy z hz w hw
    rw [prodElem, p2_entry]
    exact hb (.inr (.inr ((⟨x,hx⟩, ⟨y,hy⟩), (⟨z,hz⟩, ⟨w,hw⟩))))

end

end
end ThermalTriviality
