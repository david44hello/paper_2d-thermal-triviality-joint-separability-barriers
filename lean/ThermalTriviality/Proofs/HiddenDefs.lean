-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.Examples
public import Mathlib.Analysis.Matrix.Order

/-!
# Flag sectors and operators for hidden coherence
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality
noncomputable section

abbrev p1_R (m : ℕ) := Reg m × Reg m
abbrev p1_H (m : ℕ) := Arm m × Arm m
abbrev p1_M (m : ℕ) := Matrix (p1_H m) (p1_H m) ℂ

def p1_E (m : ℕ) (i : Fin 2) : Matrix (Arm m) (Reg m) ℂ :=
  fun a r => if a = (fun _ => i, r) then 1 else 0

def p1_J (m : ℕ) (i j : Fin 2) : Matrix (p1_H m) (p1_R m) ℂ :=
  p1_E m i ⊗ₖ p1_E m j

def p1_P (m : ℕ) (i j : Fin 2) : p1_M m :=
  p1_J m i j * (p1_J m i j)ᴴ

def p1_e (m : ℕ) : ℝ := Real.exp (-(m : ℝ))
def p1_s (m : ℕ) : ℝ := Real.sqrt (p1_e m)
def p1_D (m : ℕ) : ℝ := (regDim m : ℝ) ^ 2
def p1_Z (m : ℕ) : ℝ := (3 + p1_e m) * p1_D m

variable {m : ℕ} (V : Matrix (p1_R m) (p1_R m) ℂ)

def p1_T : p1_M m := p1_J m 0 0 * V * (p1_J m 1 1)ᴴ

def p1_C : p1_M m := p1_T V + (p1_T V)ᴴ

def p1_G₀ (m : ℕ) : p1_M m :=
  p1_P m 0 0 + p1_P m 0 1 + p1_P m 1 0 + p1_e m • p1_P m 1 1

def p1_G : p1_M m := p1_G₀ m + p1_s m • p1_C V

def p1_W : p1_M m :=
  (1 / 1000 : ℝ) • (p1_P m 0 1 + p1_P m 1 0) - (p1_s m)⁻¹ • p1_C V

def p1_Q (m : ℕ) : p1_M m := (1 / 2 : ℂ) • (1 + flagTilt m)

end
end ThermalTriviality
