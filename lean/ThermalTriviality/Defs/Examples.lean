-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The explicit examples of the barrier catalogue

* Two qubits: the basis vectors `|ij⟩`, rank-one projectors `|v⟩⟨v|`, `Ψ⁺ = (|01⟩ + |10⟩)/√2`,
  the operators `G` of the two-sided relative approximation barrier, and the dominated-branch
  state `ρ = (1 - δ)|ψ⟩⟨ψ| + δ I/4`.
* The swap operator `F` on `ℂ^d ⊗ ℂ^d` and the normalized projector onto the antisymmetric
  subspace, `ω = (I - F)/(d² - d)`.
* The uniform unit vector `u = d^{-1/2} Σ_j |j⟩`.
* Collider labels: three independent fair bits `M, N, Z`, labels `ℓ⁻ = M ∧ Z`, `ℓ⁺ = N ∧ Z`,
  and the law of `(M, N)` obtained by replacing the law of `(M, N)` given `ℓ` by the product of its
  conditional marginals.
* The flag tilt `Q₁` of the hidden-coherence construction: `diag(e^{-1/2}, e^{1/2})` on every flag
  qubit of both arms and the identity on the registers.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace ThermalTriviality

section Flags

/-- The single flag-qubit factor `diag(e^{-1/2}, e^{1/2})`, as its diagonal. -/
noncomputable def qubitTilt : Fin 2 → ℝ :=
  ![Real.exp (-(1 / 2)), Real.exp (1 / 2)]

/-- The flag tilt `Q₁`: the product of `diag(e^{-1/2}, e^{1/2})` over the flag qubits of both arms,
with the identity on the registers. -/
noncomputable def flagTilt (m : ℕ) : Matrix (Arm m × Arm m) (Arm m × Arm m) ℂ :=
  diagonal fun p => (((∏ k, qubitTilt (p.1.1 k)) * ∏ k, qubitTilt (p.2.1 k) : ℝ) : ℂ)

end Flags

section Qubits

/-- The two-qubit basis vector `|ij⟩`. -/
def ket2 (i j : Fin 2) : Fin 2 × Fin 2 → ℂ :=
  Pi.single (i, j) 1

/-- The rank-one operator `|v⟩⟨v|`. -/
def proj {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  vecMulVec v (star v)

/-- `Ψ⁺ = (|01⟩ + |10⟩)/√2`. -/
noncomputable def psiPlus : Fin 2 × Fin 2 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket2 0 1 + ket2 1 0)

/-- `G = (1 - η)|00⟩⟨00| + η|Ψ⁺⟩⟨Ψ⁺| + ε I`. -/
noncomputable def relApproxG (η ε : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 - η : ℝ) : ℂ) • proj (ket2 0 0) + (η : ℂ) • proj psiPlus + (ε : ℂ) • 1

/-- `ψ = √(1 - η)|00⟩ + √η|11⟩`. -/
noncomputable def entangledPsi (η : ℝ) : Fin 2 × Fin 2 → ℂ :=
  (Real.sqrt (1 - η) : ℂ) • ket2 0 0 + (Real.sqrt η : ℂ) • ket2 1 1

/-- `G = (1 - 4ε)|ψ⟩⟨ψ| + ε I` with `ψ = √(1 - η)|00⟩ + √η|11⟩`. -/
noncomputable def lowerApproxG (η ε : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 - 4 * ε : ℝ) : ℂ) • proj (entangledPsi η) + (ε : ℂ) • 1

/-- `ψ = √(1 - a²)|00⟩ + a|11⟩`. -/
noncomputable def branchPsi (a : ℝ) : Fin 2 × Fin 2 → ℂ :=
  (Real.sqrt (1 - a ^ 2) : ℂ) • ket2 0 0 + (a : ℂ) • ket2 1 1

/-- `ρ = (1 - δ)|ψ⟩⟨ψ| + δ I/4` with `ψ = √(1 - a²)|00⟩ + a|11⟩`. -/
noncomputable def branchRho (a δ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 - δ : ℝ) : ℂ) • proj (branchPsi a) + ((δ / 4 : ℝ) : ℂ) • 1

end Qubits

section Swap

/-- The swap operator `F |i⟩ ⊗ |j⟩ = |j⟩ ⊗ |i⟩` on `ℂ^d ⊗ ℂ^d`. -/
def swapOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- The normalized projector onto the antisymmetric subspace of `ℂ^d ⊗ ℂ^d`,
`ω = (I - F)/(d² - d)`. -/
noncomputable def antisymState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((((d : ℝ) ^ 2 - d)⁻¹ : ℝ) : ℂ) • (1 - swapOp d)

/-- The uniform unit vector `u = d^{-1/2} Σ_j |j⟩`. -/
noncomputable def uniformVec (d : ℕ) : Fin d → ℂ :=
  fun _ => ((1 / Real.sqrt d : ℝ) : ℂ)

end Swap

section Collider

/-- The labels `(ℓ⁻, ℓ⁺) = (M ∧ Z, N ∧ Z)`. -/
def colliderLabel (M N Z : Bool) : Bool × Bool :=
  (M && Z, N && Z)

/-- `P(ℓ)` for three independent fair bits. -/
def colliderLabelProb (l : Bool × Bool) : ℚ :=
  ∑ M : Bool, ∑ N : Bool, ∑ Z : Bool, if colliderLabel M N Z = l then 1 / 8 else 0

/-- `P(M = m | ℓ)`. -/
def colliderCondM (l : Bool × Bool) (m : Bool) : ℚ :=
  (∑ N : Bool, ∑ Z : Bool, if colliderLabel m N Z = l then 1 / 8 else 0) / colliderLabelProb l

/-- `P(N = n | ℓ)`. -/
def colliderCondN (l : Bool × Bool) (n : Bool) : ℚ :=
  (∑ M : Bool, ∑ Z : Bool, if colliderLabel M n Z = l then 1 / 8 else 0) / colliderLabelProb l

/-- The law of `(M, N)` after replacing the law of `(M, N)` given `ℓ` by the product of its
conditional marginals: `Σ_ℓ P(ℓ) P(M | ℓ) P(N | ℓ)`. -/
def colliderReplaced (m n : Bool) : ℚ :=
  ∑ l : Bool × Bool, colliderLabelProb l * colliderCondM l m * colliderCondN l n

/-- The Shannon entropy in bits of a law on `(M, N)`. -/
noncomputable def entropyBits (P : Bool → Bool → ℚ) : ℝ :=
  -∑ m : Bool, ∑ n : Bool, ((P m n : ℚ) : ℝ) * Real.logb 2 (P m n)

end Collider

end ThermalTriviality
