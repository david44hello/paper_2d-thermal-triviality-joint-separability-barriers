-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality.Defs.LatticeTheoremD
public import ThermalTriviality.Proofs.Duality
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Section 8 Core: Shell Commutator Bound (8.1), Lemma 8.2 (Thermal Mirror Moment), and Lemma 8.3 (Decay-Free Variance Floor)

All constants are genuinely **uniform** over ALL finite lattices `Λ ⊆ ℤ^D`, bounded-range
bounded-strength bounded-degree Hamiltonians `H`, admissible geometries `geom`, bounded single-arm
canonical fields `A = ∑_i A_i`, and bounded line-evolution products `F` (all quantifiers over
`(Λ, H, geom, A, F)` sit **inside** `∃ C` / `∃ c₀`).

* **Display (8.1):** Uniform shell-commutator norm bound
  `‖[X, Y]‖ ≤ C' * ‖b‖₂ * ‖c‖₂` for two centered shell-weighted sums with bounded center multiplicity.
* **Lemma 8.2 (`lem:D-moment`):** Derives `erfAdH` and `expErfcAdH` shell bounds from standard
  Lieb–Robinson propagation (`GoILocalityInputs.lr_realtime_ball`, with shell commutators proved
  in Lean) and constructs the thermal
  mirror `D_* = Herm(Ω⁻¹ (G - erf(σ ad_H) G) Ω)` for `A_* = A` or any single arm `A_i`, satisfying
  `‖e^{s A_*} Ψ_t e^{-s D_*}‖₂ ≤ exp(C σ (v + min(u, √(v w))) |s| + C_σ v s²)` with `C` independent
  of `σ` and both `C, C_σ` uniform in `(Λ, H, geom, A, F)`, plus arm-localized truncation
  `SupportedOn (geom.Uplus i) D_loc` at additional cost `+ C_σ e^{-g} |s|`.
* **Lemma 8.3 (`lem:D-var`):** Exact second-derivative identity `(log Z)''(t) = Var_{γ_t}(A)` and
  uniform decay-free variance floor `Var_{γ_t}(A) ≥ c₀ v` for `0 ≤ t ≤ 1`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace ThermalTriviality

section ShellCommutator

open scoped Matrix.Norms.L2Operator

lemma siteDist_self {D : ℕ} (x : Site D) : siteDist x x = 0 := by
  simp [siteDist]

lemma siteDist_symm {D : ℕ} (x y : Site D) : siteDist x y = siteDist y x := by
  unfold siteDist
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

lemma siteDist_triangle {D : ℕ} (x y z : Site D) :
    siteDist x z ≤ siteDist x y + siteDist y z := by
  unfold siteDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h : x k - z k = (x k - y k) + (y k - z k) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

lemma coord_natAbs_le_siteDist {D : ℕ} (x y : Site D) (k : Fin D) :
    (x k - y k).natAbs ≤ siteDist x y :=
  Finset.single_le_sum (f := fun j => (x j - y j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)

lemma mem_Icc_of_siteDist_le {D : ℕ} {x y : Site D} {r : ℕ} (h : siteDist y x ≤ r) (k : Fin D) :
    y k ∈ Finset.Icc (x k - (r : ℤ)) (x k + (r : ℤ)) := by
  have hk : (y k - x k).natAbs ≤ r := (coord_natAbs_le_siteDist y x k).trans h
  have hk' : |(y k - x k : ℤ)| ≤ (r : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hk
  rcases abs_le.mp hk' with ⟨h1, h2⟩
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Volume of any lattice ball of radius `r` in `ℤ^D` is at most `(2 * r + 1) ^ D`. -/
theorem card_ball_le {D : ℕ} (Λ : Finset (Site D)) (x : Site D) (r : ℕ) :
    (Λ.filter fun y => siteDist y x ≤ r).card ≤ (2 * r + 1) ^ D := by
  let box : Finset (Site D) :=
    Fintype.piFinset fun k : Fin D => Finset.Icc (x k - (r : ℤ)) (x k + (r : ℤ))
  have hsub : Λ.filter (fun y => siteDist y x ≤ r) ⊆ box := by
    intro y hy
    rw [Fintype.mem_piFinset]
    exact mem_Icc_of_siteDist_le (Finset.mem_filter.mp hy).2
  have hbox : box.card = (2 * r + 1) ^ D := by
    rw [Fintype.card_piFinset]
    have hcard : ∀ k : Fin D,
        (Finset.Icc (x k - (r : ℤ)) (x k + (r : ℤ))).card = 2 * r + 1 := by
      intro k
      rw [Int.card_Icc]
      omega
    simp [hcard]
  exact (Finset.card_le_card hsub).trans hbox.le

lemma poly_ball_mul_exp_neg_le (D r : ℕ) :
    ((2 * r + 1 : ℝ) ^ D) * Real.exp (-(r : ℝ)) ≤ (2 * (D : ℝ) + 1) ^ D := by
  by_cases hD : D = 0
  · subst hD
    simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
  · have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD
    have h1 : 2 * (r : ℝ) + 1 ≤ (2 * (D : ℝ) + 1) * Real.exp ((r : ℝ) / (D : ℝ)) := by
      have hexp : 1 + (r : ℝ) / (D : ℝ) ≤ Real.exp ((r : ℝ) / (D : ℝ)) := by
        linarith [Real.add_one_le_exp ((r : ℝ) / (D : ℝ))]
      have hlin : 2 * (r : ℝ) + 1 ≤ (2 * (D : ℝ) + 1) * (1 + (r : ℝ) / (D : ℝ)) := by
        have hdiv : (2 * (D : ℝ) + 1) * ((r : ℝ) / (D : ℝ)) = 2 * (r : ℝ) + (r : ℝ) / (D : ℝ) := by
          field_simp
        rw [mul_add, mul_one, hdiv]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) / (D : ℝ) := by positivity
        linarith
      exact hlin.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    have hpow : (2 * (r : ℝ) + 1) ^ D ≤
        (2 * (D : ℝ) + 1) ^ D * (Real.exp ((r : ℝ) / (D : ℝ))) ^ D := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 D
    have hexpD : (Real.exp ((r : ℝ) / (D : ℝ))) ^ D = Real.exp (r : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [hexpD] at hpow
    calc ((2 * r + 1 : ℝ) ^ D) * Real.exp (-(r : ℝ))
        ≤ ((2 * (D : ℝ) + 1) ^ D * Real.exp (r : ℝ)) * Real.exp (-(r : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = (2 * (D : ℝ) + 1) ^ D * (Real.exp (r : ℝ) * Real.exp (-(r : ℝ))) := by ring
      _ = (2 * (D : ℝ) + 1) ^ D := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma poly_one_add_mul_exp_neg_half_le (D r : ℕ) :
    ((1 + (r : ℝ)) ^ D) * Real.exp (-((1 / 2 : ℝ) * (r : ℝ))) ≤ (2 * (D : ℝ) + 1) ^ D := by
  by_cases hD : D = 0
  · subst hD
    simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
  · have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD
    have h1 : 1 + (r : ℝ) ≤ (2 * (D : ℝ) + 1) * Real.exp ((r : ℝ) / (2 * (D : ℝ))) := by
      have hexp : 1 + (r : ℝ) / (2 * (D : ℝ)) ≤ Real.exp ((r : ℝ) / (2 * (D : ℝ))) := by
        linarith [Real.add_one_le_exp ((r : ℝ) / (2 * (D : ℝ)))]
      have hlin : 1 + (r : ℝ) ≤ (2 * (D : ℝ) + 1) * (1 + (r : ℝ) / (2 * (D : ℝ))) := by
        have hdiv : (2 * (D : ℝ) + 1) * ((r : ℝ) / (2 * (D : ℝ))) =
            (r : ℝ) + (r : ℝ) / (2 * (D : ℝ)) := by
          field_simp
        rw [mul_add, mul_one, hdiv]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) / (2 * (D : ℝ)) := by positivity
        linarith
      exact hlin.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    have hpow : (1 + (r : ℝ)) ^ D ≤
        (2 * (D : ℝ) + 1) ^ D * (Real.exp ((r : ℝ) / (2 * (D : ℝ)))) ^ D := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 D
    have hexpD : (Real.exp ((r : ℝ) / (2 * (D : ℝ)))) ^ D = Real.exp ((1 / 2 : ℝ) * (r : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [hexpD] at hpow
    calc ((1 + (r : ℝ)) ^ D) * Real.exp (-((1 / 2 : ℝ) * (r : ℝ)))
        ≤ ((2 * (D : ℝ) + 1) ^ D * Real.exp ((1 / 2 : ℝ) * (r : ℝ))) *
            Real.exp (-((1 / 2 : ℝ) * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = (2 * (D : ℝ) + 1) ^ D *
            (Real.exp ((1 / 2 : ℝ) * (r : ℝ)) * Real.exp (-((1 / 2 : ℝ) * (r : ℝ)))) := by ring
      _ = (2 * (D : ℝ) + 1) ^ D := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma poly_one_add_le_mul_exp_half (D r : ℕ) :
    (1 + (r : ℝ)) ^ D ≤ (2 * (D : ℝ) + 1) ^ D * Real.exp ((1 / 2 : ℝ) * (r : ℝ)) := by
  calc (1 + (r : ℝ)) ^ D
      = (((1 + (r : ℝ)) ^ D) * Real.exp (-((1 / 2 : ℝ) * (r : ℝ)))) *
          Real.exp ((1 / 2 : ℝ) * (r : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (2 * (D : ℝ) + 1) ^ D * Real.exp ((1 / 2 : ℝ) * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right (poly_one_add_mul_exp_neg_half_le D r) (Real.exp_nonneg _)

lemma poly_one_add_le_mul_exp (D r : ℕ) :
    (1 + (r : ℝ)) ^ D ≤ (2 * (D : ℝ) + 1) ^ D * Real.exp (r : ℝ) := by
  refine (poly_one_add_le_mul_exp_half D r).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) r]

lemma sum_range_exp_neg_le {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    ∑ n ∈ Finset.range N, Real.exp (-(μ * (n : ℝ))) ≤ 1 / (1 - Real.exp (-μ)) := by
  let q := Real.exp (-μ)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have heq : ∀ n : ℕ, Real.exp (-(μ * (n : ℝ))) = q ^ n := by
    intro n
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [heq]
  rw [geom_sum_eq (ne_of_lt hq1)]
  have hrew : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    have hne : q - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1)
    have hne' : 1 - q ≠ 0 := ne_of_gt h1q
    field_simp
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le N]) h1q.le

lemma sum_fin_exp_neg_le {μ : ℝ} (hμ : 0 < μ) (R : ℕ) :
    ∑ r : Fin (R + 1), Real.exp (-(μ * (r.val : ℝ))) ≤ 1 / (1 - Real.exp (-μ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun n => Real.exp (-(μ * (n : ℝ)))) (R + 1)]
  exact sum_range_exp_neg_le hμ (R + 1)

lemma sum_Icc_exp_neg_natAbs_le {μ : ℝ} (hμ : 0 < μ) (x₀ : ℤ) (N : ℕ) :
    ∑ z ∈ Finset.Icc (x₀ - (N : ℤ)) (x₀ + (N : ℤ)),
      Real.exp (-(μ * ((x₀ - z).natAbs : ℝ))) ≤
      (1 + Real.exp (-μ)) / (1 - Real.exp (-μ)) := by
  let I := Finset.Icc (x₀ - (N : ℤ)) (x₀ + (N : ℤ))
  let f : ℤ → ℝ := fun z => Real.exp (-(μ * ((x₀ - z).natAbs : ℝ)))
  have hsplit : ∑ z ∈ I, f z =
      (∑ z ∈ I.filter (fun z => z ≤ x₀), f z) +
      (∑ z ∈ I.filter (fun z => ¬ z ≤ x₀), f z) :=
    (Finset.sum_filter_add_sum_filter_not I (fun z => z ≤ x₀) f).symm
  change ∑ z ∈ I, f z ≤ _
  rw [hsplit]
  have hle : I.filter (fun z => z ≤ x₀) ⊆ (Finset.range (N + 1)).image (fun n : ℕ => x₀ - (n : ℤ)) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzI, hzx⟩
    rcases Finset.mem_Icc.mp hzI with ⟨hlo, _⟩
    rw [Finset.mem_image]
    refine ⟨(x₀ - z).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hgt : I.filter (fun z => ¬ z ≤ x₀) ⊆
      (Finset.range N).image (fun n : ℕ => x₀ + 1 + (n : ℤ)) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzI, hzx⟩
    rcases Finset.mem_Icc.mp hzI with ⟨_, hhi⟩
    rw [Finset.mem_image]
    refine ⟨(z - x₀ - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hinj1 : Set.InjOn (fun n : ℕ => x₀ - (n : ℤ)) (Finset.range (N + 1)) := by
    intro a _ b _ hab
    dsimp only at hab
    exact Int.ofNat_inj.mp (by linarith)
  have hinj2 : Set.InjOn (fun n : ℕ => x₀ + 1 + (n : ℤ)) (Finset.range N) := by
    intro a _ b _ hab
    dsimp only at hab
    exact Int.ofNat_inj.mp (by linarith)
  have h1 : ∑ z ∈ I.filter (fun z => z ≤ x₀), f z ≤ 1 / (1 - Real.exp (-μ)) := by
    calc ∑ z ∈ I.filter (fun z => z ≤ x₀), f z
        ≤ ∑ z ∈ (Finset.range (N + 1)).image (fun n : ℕ => x₀ - (n : ℤ)), f z :=
          Finset.sum_le_sum_of_subset_of_nonneg hle (fun _ _ _ => Real.exp_nonneg _)
      _ = ∑ n ∈ Finset.range (N + 1), f (x₀ - (n : ℤ)) :=
          Finset.sum_image hinj1
      _ = ∑ n ∈ Finset.range (N + 1), Real.exp (-(μ * (n : ℝ))) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only [f]
          have : (x₀ - (x₀ - (n : ℤ))).natAbs = n := by omega
          rw [this]
      _ ≤ 1 / (1 - Real.exp (-μ)) := sum_range_exp_neg_le hμ (N + 1)
  have h2 : ∑ z ∈ I.filter (fun z => ¬ z ≤ x₀), f z ≤ Real.exp (-μ) / (1 - Real.exp (-μ)) := by
    calc ∑ z ∈ I.filter (fun z => ¬ z ≤ x₀), f z
        ≤ ∑ z ∈ (Finset.range N).image (fun n : ℕ => x₀ + 1 + (n : ℤ)), f z :=
          Finset.sum_le_sum_of_subset_of_nonneg hgt (fun _ _ _ => Real.exp_nonneg _)
      _ = ∑ n ∈ Finset.range N, f (x₀ + 1 + (n : ℤ)) :=
          Finset.sum_image hinj2
      _ = Real.exp (-μ) * ∑ n ∈ Finset.range N, Real.exp (-(μ * (n : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only [f]
          have : (x₀ - (x₀ + 1 + (n : ℤ))).natAbs = n + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp (-μ) * (1 / (1 - Real.exp (-μ))) :=
          mul_le_mul_of_nonneg_left (sum_range_exp_neg_le hμ N) (Real.exp_nonneg _)
      _ = Real.exp (-μ) / (1 - Real.exp (-μ)) := by ring
  calc (∑ z ∈ I.filter (fun z => z ≤ x₀), f z) + (∑ z ∈ I.filter (fun z => ¬ z ≤ x₀), f z)
      ≤ 1 / (1 - Real.exp (-μ)) + Real.exp (-μ) / (1 - Real.exp (-μ)) := add_le_add h1 h2
    _ = (1 + Real.exp (-μ)) / (1 - Real.exp (-μ)) := by ring

/-- Uniform bound on `∑_{y ∈ T} e^{-μ dist(x, y)}` over any finite subset `T ⊆ ℤ^D`. -/
theorem sum_exp_neg_siteDist_le {D : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (T : Finset (Site D)) (x : Site D) :
    ∑ y ∈ T, Real.exp (-(μ * (siteDist x y : ℝ))) ≤
      ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ D := by
  let N : ℕ := T.sup (fun y => siteDist y x)
  let box : Finset (Site D) :=
    Fintype.piFinset fun k : Fin D => Finset.Icc (x k - (N : ℤ)) (x k + (N : ℤ))
  have hsub : T ⊆ box := by
    intro y hy
    rw [Fintype.mem_piFinset]
    exact mem_Icc_of_siteDist_le (Finset.le_sup (f := fun z => siteDist z x) hy)
  calc ∑ y ∈ T, Real.exp (-(μ * (siteDist x y : ℝ)))
      ≤ ∑ y ∈ box, Real.exp (-(μ * (siteDist x y : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.exp_nonneg _)
    _ = ∑ y ∈ box, ∏ k : Fin D, Real.exp (-(μ * ((x k - y k).natAbs : ℝ))) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Real.exp_sum]
        congr 1
        unfold siteDist
        rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    _ = ∏ k : Fin D, ∑ z ∈ Finset.Icc (x k - (N : ℤ)) (x k + (N : ℤ)),
          Real.exp (-(μ * ((x k - z).natAbs : ℝ))) := by
        exact (Finset.prod_univ_sum
          (fun k : Fin D => Finset.Icc (x k - (N : ℤ)) (x k + (N : ℤ)))
          (fun k z => Real.exp (-(μ * ((x k - z).natAbs : ℝ))))).symm
    _ ≤ ∏ _k : Fin D, ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) := by
        exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
          (fun k _ => sum_Icc_exp_neg_natAbs_le hμ (x k) N)
    _ = ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ D := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma sum_exp_neg_siteDist_centers_le {D M : ℕ} {J : Type*} [Fintype J]
    {μ : ℝ} (hμ : 0 < μ) (c : J → Site D)
    (hM : ∀ y : Site D, (Finset.univ.filter fun k : J => c k = y).card ≤ M)
    (x : Site D) :
    ∑ k : J, Real.exp (-(μ * (siteDist x (c k) : ℝ))) ≤
      (M : ℝ) * ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ D := by
  classical
  have hpart : ∑ k : J, Real.exp (-(μ * (siteDist x (c k) : ℝ))) =
      ∑ y ∈ Finset.univ.image c,
        ((Finset.univ.filter fun k : J => c k = y).card : ℝ) *
          Real.exp (-(μ * (siteDist x y : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (fun k _ => Finset.mem_image_of_mem c (Finset.mem_univ k))]
    refine Finset.sum_congr rfl fun y _ => ?_
    trans ∑ k ∈ Finset.univ.filter (fun k : J => c k = y), Real.exp (-(μ * (siteDist x y : ℝ)))
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    · simp
  rw [hpart]
  calc ∑ y ∈ Finset.univ.image c,
        ((Finset.univ.filter fun k : J => c k = y).card : ℝ) *
          Real.exp (-(μ * (siteDist x y : ℝ)))
      ≤ ∑ y ∈ Finset.univ.image c, (M : ℝ) * Real.exp (-(μ * (siteDist x y : ℝ))) := by
        refine Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hM y) (Real.exp_nonneg _)
    _ = (M : ℝ) * ∑ y ∈ Finset.univ.image c, Real.exp (-(μ * (siteDist x y : ℝ))) := by
        rw [← Finset.mul_sum]
    _ ≤ (M : ℝ) * ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ D :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_siteDist_le hμ _ x) (Nat.cast_nonneg M)

/-- Schur / Cauchy–Schwarz kernel bound on `ℤ^D` for two center maps with bounded multiplicities. -/
theorem schur_siteDist_bound {D M₁ M₂ : ℕ} {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {μ : ℝ} (hμ : 0 < μ)
    (c₁ : J₁ → Site D) (b : J₁ → ℝ) (c₂ : J₂ → Site D) (c : J₂ → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hc : ∀ k, 0 ≤ c k)
    (hM₁ : ∀ x : Site D, (Finset.univ.filter fun j : J₁ => c₁ j = x).card ≤ M₁)
    (hM₂ : ∀ x : Site D, (Finset.univ.filter fun k : J₂ => c₂ k = x).card ≤ M₂) :
    ∑ j : J₁, ∑ k : J₂, b j * c k * Real.exp (-(μ * (siteDist (c₁ j) (c₂ k) : ℝ))) ≤
      Real.sqrt (((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) *
        ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ D *
        Real.sqrt (∑ j : J₁, (b j) ^ 2) * Real.sqrt (∑ k : J₂, (c k) ^ 2) := by
  let K : J₁ × J₂ → ℝ := fun p => Real.exp (-(μ * (siteDist (c₁ p.1) (c₂ p.2) : ℝ)))
  let L : ℝ := ((1 + Real.exp (-μ)) / (1 - Real.exp (-μ))) ^ D
  have hS_eq : ∑ j : J₁, ∑ k : J₂, b j * c k * Real.exp (-(μ * (siteDist (c₁ j) (c₂ k) : ℝ))) =
      ∑ p : J₁ × J₂, (b p.1 * Real.sqrt (K p)) * (c p.2 * Real.sqrt (K p)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hKnn : 0 ≤ K (j, k) := Real.exp_nonneg _
    calc b j * c k * K (j, k)
        = b j * c k * (Real.sqrt (K (j, k)) * Real.sqrt (K (j, k))) := by
          rw [Real.mul_self_sqrt hKnn]
      _ = (b j * Real.sqrt (K (j, k))) * (c k * Real.sqrt (K (j, k))) := by ring
  have hS_nn : 0 ≤ ∑ j : J₁, ∑ k : J₂,
      b j * c k * Real.exp (-(μ * (siteDist (c₁ j) (c₂ k) : ℝ))) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hb j) (hc k)) (Real.exp_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (J₁ × J₂))
    (fun p => b p.1 * Real.sqrt (K p)) (fun p => c p.2 * Real.sqrt (K p))
  have hsum1 : ∑ p : J₁ × J₂, (b p.1 * Real.sqrt (K p)) ^ 2 ≤
      ((M₂ : ℝ) + 1) * L * ∑ j : J₁, (b j) ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc ∑ j : J₁, ∑ k : J₂, (b j * Real.sqrt (K (j, k))) ^ 2
        = ∑ j : J₁, (b j) ^ 2 * ∑ k : J₂, K (j, k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow, Real.sq_sqrt (Real.exp_nonneg _)]
      _ ≤ ∑ j : J₁, (b j) ^ 2 * (((M₂ : ℝ) + 1) * L) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h1 := sum_exp_neg_siteDist_centers_le hμ c₂ hM₂ (c₁ j)
          have hLnn : 0 ≤ L := by
            dsimp only [L]
            have hq1 : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            have h1q : 0 < 1 - Real.exp (-μ) := sub_pos.mpr hq1
            positivity
          linarith
      _ = ((M₂ : ℝ) + 1) * L * ∑ j : J₁, (b j) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  have hsum2 : ∑ p : J₁ × J₂, (c p.2 * Real.sqrt (K p)) ^ 2 ≤
      ((M₁ : ℝ) + 1) * L * ∑ k : J₂, (c k) ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    calc ∑ k : J₂, ∑ j : J₁, (c k * Real.sqrt (K (j, k))) ^ 2
        = ∑ k : J₂, (c k) ^ 2 * ∑ j : J₁, K (j, k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, Real.sq_sqrt (Real.exp_nonneg _)]
      _ ≤ ∑ k : J₂, (c k) ^ 2 * (((M₁ : ℝ) + 1) * L) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hsym : ∑ j : J₁, K (j, k) =
              ∑ j : J₁, Real.exp (-(μ * (siteDist (c₂ k) (c₁ j) : ℝ))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [K]; rw [siteDist_symm]
          rw [hsym]
          have h1 := sum_exp_neg_siteDist_centers_le hμ c₁ hM₁ (c₂ k)
          have hLnn : 0 ≤ L := by
            dsimp only [L]
            have hq1 : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            have h1q : 0 < 1 - Real.exp (-μ) := sub_pos.mpr hq1
            positivity
          linarith
      _ = ((M₁ : ℝ) + 1) * L * ∑ k : J₂, (c k) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  have hLnn : 0 ≤ L := by
    dsimp only [L]
    have hq1 : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1q : 0 < 1 - Real.exp (-μ) := sub_pos.mpr hq1
    positivity
  have hRHS_nn : 0 ≤ Real.sqrt (((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) * L *
      Real.sqrt (∑ j : J₁, (b j) ^ 2) * Real.sqrt (∑ k : J₂, (c k) ^ 2) := by positivity
  rw [← Real.sqrt_sq hS_nn, ← Real.sqrt_sq hRHS_nn]
  apply Real.sqrt_le_sqrt
  rw [hS_eq]
  refine hCS.trans ?_
  have hmul := mul_le_mul hsum1 hsum2
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)
  refine hmul.trans (le_of_eq ?_)
  have hMnn : 0 ≤ ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1) := by positivity
  have hBnn : 0 ≤ ∑ j : J₁, (b j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCnn : 0 ≤ ∑ k : J₂, (c k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (((M₂ : ℝ) + 1) * L * ∑ j : J₁, (b j) ^ 2) * (((M₁ : ℝ) + 1) * L * ∑ k : J₂, (c k) ^ 2)
      = (((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) * L ^ 2 *
          (∑ j : J₁, (b j) ^ 2) * (∑ k : J₂, (c k) ^ 2) := by ring
    _ = (Real.sqrt (((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1))) ^ 2 * L ^ 2 *
          (Real.sqrt (∑ j : J₁, (b j) ^ 2)) ^ 2 * (Real.sqrt (∑ k : J₂, (c k) ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt hMnn, Real.sq_sqrt hBnn, Real.sq_sqrt hCnn]
    _ = (Real.sqrt (((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) * L *
          Real.sqrt (∑ j : J₁, (b j) ^ 2) * Real.sqrt (∑ k : J₂, (c k) ^ 2)) ^ 2 := by ring

/-! ### `SupportedOn` algebra and disjoint-support commutation -/

lemma SupportedOn.zero {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D)) :
    SupportedOn S (0 : Matrix (Config Λ d) (Config Λ d) ℂ) :=
  ⟨0, fun _ _ => by simp⟩

lemma SupportedOn.one {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D)) :
    SupportedOn S (1 : Matrix (Config Λ d) (Config Λ d) ℂ) := by
  refine ⟨1, fun p q => ?_⟩
  split_ifs with h
  · simp only [Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hneq : (fun y : {y : Site D // y ∈ S ∩ Λ} => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) ≠
          (fun y : {y : Site D // y ∈ S ∩ Λ} => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
        intro heq
        apply hpq
        funext x
        by_cases hxS : x.1 ∈ S
        · exact congrFun heq ⟨x.1, Finset.mem_inter.mpr ⟨hxS, x.2⟩⟩
        · exact h x hxS
      simp [hpq, hneq]
  · have hpq : p ≠ q := by
      intro heq; subst heq; exact h (fun _ _ => rfl)
    simp [Matrix.one_apply_ne hpq]

lemma SupportedOn.smul {D d : ℕ} {Λ : Finset (Site D)} {S : Finset (Site D)}
    {O : Matrix (Config Λ d) (Config Λ d) ℂ} (hO : SupportedOn S O) (c : ℂ) :
    SupportedOn S (c • O) := by
  rcases hO with ⟨O_loc, hO_loc⟩
  refine ⟨c • O_loc, fun p q => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, hO_loc p q]
  split_ifs <;> ring

lemma SupportedOn.neg {D d : ℕ} {Λ : Finset (Site D)} {S : Finset (Site D)}
    {O : Matrix (Config Λ d) (Config Λ d) ℂ} (hO : SupportedOn S O) :
    SupportedOn S (-O) := by
  simpa using hO.smul (-1 : ℂ)

lemma SupportedOn.add {D d : ℕ} {Λ : Finset (Site D)} {S : Finset (Site D)}
    {O₁ O₂ : Matrix (Config Λ d) (Config Λ d) ℂ}
    (h₁ : SupportedOn S O₁) (h₂ : SupportedOn S O₂) :
    SupportedOn S (O₁ + O₂) := by
  rcases h₁ with ⟨L₁, hL₁⟩
  rcases h₂ with ⟨L₂, hL₂⟩
  refine ⟨L₁ + L₂, fun p q => ?_⟩
  simp only [Matrix.add_apply, hL₁ p q, hL₂ p q]
  split_ifs <;> simp

lemma SupportedOn.sub {D d : ℕ} {Λ : Finset (Site D)} {S : Finset (Site D)}
    {O₁ O₂ : Matrix (Config Λ d) (Config Λ d) ℂ}
    (h₁ : SupportedOn S O₁) (h₂ : SupportedOn S O₂) :
    SupportedOn S (O₁ - O₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

lemma SupportedOn.sum {D d : ℕ} {Λ : Finset (Site D)} {ι : Type*} (s : Finset ι)
    (S : Finset (Site D)) (f : ι → Matrix (Config Λ d) (Config Λ d) ℂ)
    (hf : ∀ i ∈ s, SupportedOn S (f i)) :
    SupportedOn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SupportedOn.zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ite_true {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_false {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

lemma SupportedOn.conjTranspose {D d : ℕ} {Λ : Finset (Site D)} {S : Finset (Site D)}
    {O : Matrix (Config Λ d) (Config Λ d) ℂ} (hO : SupportedOn S O) :
    SupportedOn S Oᴴ := by
  rcases hO with ⟨O_loc, hO_loc⟩
  refine ⟨O_locᴴ, fun p q => ?_⟩
  simp only [conjTranspose_apply, hO_loc q p]
  have hiff : (∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → q x = p x) ↔
      (∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x) :=
    ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩
  by_cases h : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [ite_true (hiff.mpr h), ite_true h]
  · rw [ite_false (mt hiff.mp h), ite_false h, star_zero]

lemma SupportedOn.hermPart {D d : ℕ} {Λ : Finset (Site D)} {S : Finset (Site D)}
    {O : Matrix (Config Λ d) (Config Λ d) ℂ} (hO : SupportedOn S O) :
    SupportedOn S (hermPart O) :=
  (hO.add hO.conjTranspose).smul (1 / 2 : ℂ)

lemma SupportedOn.mono {D d : ℕ} {Λ : Finset (Site D)} {S₁ S₂ : Finset (Site D)}
    (hsub : S₁ ⊆ S₂) {O : Matrix (Config Λ d) (Config Λ d) ℂ} (hO : SupportedOn S₁ O) :
    SupportedOn S₂ O := by
  rcases hO with ⟨O_loc, hO_loc⟩
  refine ⟨fun p₂ q₂ =>
    if ∀ y : {y : Site D // y ∈ S₂ ∩ Λ}, y.1 ∉ S₁ → p₂ y = q₂ y then
      O_loc (fun z => p₂ ⟨z.1, Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp z.2).1,
              (Finset.mem_inter.mp z.2).2⟩⟩)
            (fun z => q₂ ⟨z.1, Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp z.2).1,
              (Finset.mem_inter.mp z.2).2⟩⟩)
    else 0, fun p q => ?_⟩
  rw [hO_loc p q]
  by_cases h₂ : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → p x = q x
  · rw [ite_true h₂]
    dsimp only
    by_cases h₁ : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → p x = q x
    · have h₁' : ∀ y : {y : Site D // y ∈ S₂ ∩ Λ}, y.1 ∉ S₁ →
          p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ = q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ :=
        fun y hy => h₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ hy
      rw [ite_true h₁, ite_true h₁']
    · have h₁' : ¬ ∀ y : {y : Site D // y ∈ S₂ ∩ Λ}, y.1 ∉ S₁ →
          p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ = q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ := by
        intro hall
        apply h₁
        intro x hx₁
        by_cases hx₂ : x.1 ∈ S₂
        · exact hall ⟨x.1, Finset.mem_inter.mpr ⟨hx₂, x.2⟩⟩ hx₁
        · exact h₂ x hx₂
      rw [ite_false h₁, ite_false h₁']
  · have h₁ : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → p x = q x := by
      intro hall
      exact h₂ fun x hx₂ => hall x (fun hx₁ => hx₂ (hsub hx₁))
    rw [ite_false h₁, ite_false h₂]

lemma SupportedOn.mul_same {D d : ℕ} {Λ : Finset (Site D)} {S : Finset (Site D)}
    {X Y : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : SupportedOn S X) (hY : SupportedOn S Y) :
    SupportedOn S (X * Y) := by
  rcases hX with ⟨X_loc, hX_loc⟩
  rcases hY with ⟨Y_loc, hY_loc⟩
  refine ⟨X_loc * Y_loc, fun p q => ?_⟩
  simp only [Matrix.mul_apply]
  by_cases h : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [ite_true h]
    let lift : Config (S ∩ Λ) d → Config Λ d := fun u x =>
      if hx : x.1 ∈ S then u ⟨x.1, Finset.mem_inter.mpr ⟨hx, x.2⟩⟩ else p x
    have hinj : Set.InjOn lift (Finset.univ : Finset (Config (S ∩ Λ) d)) := by
      intro u₁ _ u₂ _ heq
      funext y
      have hyS : y.1 ∈ S := (Finset.mem_inter.mp y.2).1
      have hyΛ : y.1 ∈ Λ := (Finset.mem_inter.mp y.2).2
      have := congrFun heq ⟨y.1, hyΛ⟩
      simpa [lift, hyS] using this
    have hsum : ∑ r : Config Λ d, X p r * Y r q =
        ∑ u : Config (S ∩ Λ) d, X p (lift u) * Y (lift u) q := by
      trans ∑ r ∈ Finset.univ.image lift, X p r * Y r q
      · refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => ?_).symm
        have hex : ∃ x : {x : Site D // x ∈ Λ}, x.1 ∉ S ∧ r x ≠ p x := by
          by_contra hall
          push Not at hall
          apply hnot
          rw [Finset.mem_image]
          refine ⟨fun y => r ⟨y.1, (Finset.mem_inter.mp y.2).2⟩, Finset.mem_univ _, ?_⟩
          funext x
          by_cases hxS : x.1 ∈ S
          · simp [lift, hxS]
          · simp [lift, hxS, (hall x hxS).symm]
        rcases hex with ⟨x, hxS, hrx⟩
        have hpr : ¬ ∀ z : {z : Site D // z ∈ Λ}, z.1 ∉ S → p z = r z :=
          fun hall => hrx (hall x hxS).symm
        have hX0 : X p r = 0 := by rw [hX_loc p r, ite_false hpr]
        rw [hX0, zero_mul]
      · exact Finset.sum_image (f := fun r => X p r * Y r q) hinj
    rw [hsum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = lift u x := by
      intro x hxS; simp [lift, hxS]
    have h2 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → lift u x = q x := by
      intro x hxS; simp [lift, hxS, h x hxS]
    have hres : (fun y : {y : Site D // y ∈ S ∩ Λ} =>
        lift u ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) = u := by
      funext y
      have hyS : y.1 ∈ S := (Finset.mem_inter.mp y.2).1
      simp [lift, hyS]
    rw [hX_loc p (lift u), ite_true h1, hY_loc (lift u) q, ite_true h2, hres]
  · rw [ite_false h]
    apply Finset.sum_eq_zero
    intro r _
    push Not at h
    rcases h with ⟨x, hxS, hpxq⟩
    by_cases hpr : p x = r x
    · have hrq : r x ≠ q x := fun hrq => hpxq (hpr.trans hrq)
      have hnot : ¬ ∀ z : {z : Site D // z ∈ Λ}, z.1 ∉ S → r z = q z :=
        fun hall => hrq (hall x hxS)
      have hY0 : Y r q = 0 := by rw [hY_loc r q, ite_false hnot]
      rw [hY0, mul_zero]
    · have hnot : ¬ ∀ z : {z : Site D // z ∈ Λ}, z.1 ∉ S → p z = r z :=
        fun hall => hpr (hall x hxS)
      have hX0 : X p r = 0 := by rw [hX_loc p r, ite_false hnot]
      rw [hX0, zero_mul]

/-- Operators supported on disjoint lattice regions commute. -/
theorem SupportedOn.commute_of_disjoint {D d : ℕ} {Λ : Finset (Site D)}
    {S₁ S₂ : Finset (Site D)} {X Y : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : SupportedOn S₁ X) (hY : SupportedOn S₂ Y) (hdisj : Disjoint S₁ S₂) :
    X * Y = Y * X := by
  rcases hX with ⟨X_loc, hX_loc⟩
  rcases hY with ⟨Y_loc, hY_loc⟩
  ext p q
  simp only [Matrix.mul_apply]
  by_cases hout : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → x.1 ∉ S₂ → p x = q x
  · let r₁ : Config Λ d := fun x => if x.1 ∈ S₁ then q x else p x
    let r₂ : Config Λ d := fun x => if x.1 ∈ S₂ then q x else p x
    have hlhs : ∑ r : Config Λ d, X p r * Y r q = X p r₁ * Y r₁ q := by
      refine Finset.sum_eq_single r₁ (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_contra hne
      rcases mul_ne_zero_iff.mp hne with ⟨hXne, hYne⟩
      have hp : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → p x = r x := by
        by_contra hnot; rw [hX_loc p r, ite_false hnot] at hXne; exact hXne rfl
      have hq : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → r x = q x := by
        by_contra hnot; rw [hY_loc r q, ite_false hnot] at hYne; exact hYne rfl
      apply hr
      funext x
      by_cases hx1 : x.1 ∈ S₁
      · have hx2 : x.1 ∉ S₂ := Finset.disjoint_left.mp hdisj hx1
        simp [r₁, hx1, hq x hx2]
      · simp [r₁, hx1, (hp x hx1).symm]
    have hrhs : ∑ r : Config Λ d, Y p r * X r q = Y p r₂ * X r₂ q := by
      refine Finset.sum_eq_single r₂ (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_contra hne
      rcases mul_ne_zero_iff.mp hne with ⟨hYne, hXne⟩
      have hp : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → p x = r x := by
        by_contra hnot; rw [hY_loc p r, ite_false hnot] at hYne; exact hYne rfl
      have hq : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → r x = q x := by
        by_contra hnot; rw [hX_loc r q, ite_false hnot] at hXne; exact hXne rfl
      apply hr
      funext x
      by_cases hx2 : x.1 ∈ S₂
      · have hx1 : x.1 ∉ S₁ := Finset.disjoint_right.mp hdisj hx2
        simp [r₂, hx2, hq x hx1]
      · simp [r₂, hx2, (hp x hx2).symm]
    rw [hlhs, hrhs]
    have hXr1 : X p r₁ = X_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
        (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
      have hc : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → p x = r₁ x := fun x hx1 => by simp [r₁, hx1]
      rw [hX_loc p r₁, ite_true hc]
      congr 1; funext y
      have hy1 : y.1 ∈ S₁ := (Finset.mem_inter.mp y.2).1
      simp [r₁, hy1]
    have hYr1 : Y r₁ q = Y_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
        (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
      have hc : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → r₁ x = q x := by
        intro x hx2
        by_cases hx1 : x.1 ∈ S₁
        · simp [r₁, hx1]
        · simp [r₁, hx1, hout x hx1 hx2]
      rw [hY_loc r₁ q, ite_true hc]
      congr 1; funext y
      have hy2 : y.1 ∈ S₂ := (Finset.mem_inter.mp y.2).1
      have hy1 : y.1 ∉ S₁ := Finset.disjoint_right.mp hdisj hy2
      simp [r₁, hy1]
    have hYr2 : Y p r₂ = Y_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
        (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
      have hc : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₂ → p x = r₂ x := fun x hx2 => by simp [r₂, hx2]
      rw [hY_loc p r₂, ite_true hc]
      congr 1; funext y
      have hy2 : y.1 ∈ S₂ := (Finset.mem_inter.mp y.2).1
      simp [r₂, hy2]
    have hXr2 : X r₂ q = X_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
        (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
      have hc : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S₁ → r₂ x = q x := by
        intro x hx1
        by_cases hx2 : x.1 ∈ S₂
        · simp [r₂, hx2]
        · simp [r₂, hx2, hout x hx1 hx2]
      rw [hX_loc r₂ q, ite_true hc]
      congr 1; funext y
      have hy1 : y.1 ∈ S₁ := (Finset.mem_inter.mp y.2).1
      have hy2 : y.1 ∉ S₂ := Finset.disjoint_left.mp hdisj hy1
      simp [r₂, hy2]
    rw [hXr1, hYr1, hYr2, hXr2, mul_comm]
  · push Not at hout
    rcases hout with ⟨x, hx1, hx2, hpxq⟩
    have hlhs : ∑ r : Config Λ d, X p r * Y r q = 0 := by
      apply Finset.sum_eq_zero; intro r _
      by_cases hpr : p x = r x
      · have hrq : r x ≠ q x := fun hrq => hpxq (hpr.trans hrq)
        have hnot : ¬ ∀ z : {z : Site D // z ∈ Λ}, z.1 ∉ S₂ → r z = q z := fun hall => hrq (hall x hx2)
        have h0 : Y r q = 0 := by rw [hY_loc r q, ite_false hnot]
        rw [h0, mul_zero]
      · have hnot : ¬ ∀ z : {z : Site D // z ∈ Λ}, z.1 ∉ S₁ → p z = r z := fun hall => hpr (hall x hx1)
        have h0 : X p r = 0 := by rw [hX_loc p r, ite_false hnot]
        rw [h0, zero_mul]
    have hrhs : ∑ r : Config Λ d, Y p r * X r q = 0 := by
      apply Finset.sum_eq_zero; intro r _
      by_cases hpr : p x = r x
      · have hrq : r x ≠ q x := fun hrq => hpxq (hpr.trans hrq)
        have hnot : ¬ ∀ z : {z : Site D // z ∈ Λ}, z.1 ∉ S₁ → r z = q z := fun hall => hrq (hall x hx1)
        have h0 : X r q = 0 := by rw [hX_loc r q, ite_false hnot]
        rw [h0, mul_zero]
      · have hnot : ¬ ∀ z : {z : Site D // z ∈ Λ}, z.1 ∉ S₂ → p z = r z := fun hall => hpr (hall x hx2)
        have h0 : Y p r = 0 := by rw [hY_loc p r, ite_false hnot]
        rw [h0, zero_mul]
    rw [hlhs, hrhs]

lemma disjoint_balls_of_lt_siteDist {D : ℕ} (Λ : Finset (Site D))
    {x₁ x₂ : Site D} {r₁ r₂ : ℕ} (h : r₁ + r₂ < siteDist x₁ x₂) :
    Disjoint (Λ.filter fun z => siteDist z x₁ ≤ r₁)
             (Λ.filter fun z => siteDist z x₂ ≤ r₂) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have d1 := (Finset.mem_filter.mp hz1).2
  have d2 := (Finset.mem_filter.mp hz2).2
  have htri : siteDist x₁ x₂ ≤ r₁ + r₂ := by
    calc siteDist x₁ x₂ ≤ siteDist x₁ z + siteDist z x₂ := siteDist_triangle x₁ z x₂
      _ = siteDist z x₁ + siteDist z x₂ := by rw [siteDist_symm x₁ z]
      _ ≤ r₁ + r₂ := Nat.add_le_add d1 d2
  omega

/-- Single-center-to-multi-center shell commutator bound retaining the exact distance decay
`e^{-(lam / 2) * siteDist (c₁ j) (c₂ k)}` prior to Cauchy–Schwarz. -/
theorem opNorm_comm_shellWeights_sum_le {D d : ℕ} {Λ : Finset (Site D)}
    {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (c₁ : J₁ → Site D) (b : J₁ → ℝ) (c₂ : J₂ → Site D) (c : J₂ → ℝ)
    {C₁ C₂ lam : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hlam : 0 < lam)
    (hb : ∀ j, 0 ≤ b j) (hc : ∀ k, 0 ≤ c k)
    {X Y : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasShellWeights c₁ b C₁ lam X) (hY : HasShellWeights c₂ c C₂ lam Y) :
    opNorm (X * Y - Y * X) ≤
      (2 * C₁ * C₂ / (1 - Real.exp (-(lam / 2))) ^ 2) *
        ∑ j : J₁, ∑ k : J₂,
          b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ))) := by
  rcases hX with ⟨R₁, Xsh, rfl, hXsupp, hXbd⟩
  rcases hY with ⟨R₂, Ysh, rfl, hYsupp, hYbd⟩
  have hexpand :
      (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), Xsh j r₁) * (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), Ysh k r₂) -
      (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), Ysh k r₂) * (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), Xsh j r₁) =
      ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
        (Xsh j r₁ * Ysh k r₂ - Ysh k r₂ * Xsh j r₁) := by
    have hL1 : (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), Xsh j r₁) *
        (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), Ysh k r₂) =
        ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1), (Xsh j r₁ * Ysh k r₂) := by
      calc (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), Xsh j r₁) * (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), Ysh k r₂)
          = ∑ j : J₁, ((∑ r₁ : Fin (R₁ + 1), Xsh j r₁) * ∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), Ysh k r₂) :=
            Finset.sum_mul _ _ _
        _ = ∑ j : J₁, ∑ k : J₂, ((∑ r₁ : Fin (R₁ + 1), Xsh j r₁) * ∑ r₂ : Fin (R₂ + 1), Ysh k r₂) :=
            Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), (Xsh j r₁ * ∑ r₂ : Fin (R₂ + 1), Ysh k r₂) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
        _ = ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1), (Xsh j r₁ * Ysh k r₂) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
    have hL2 : (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), Ysh k r₂) *
        (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), Xsh j r₁) =
        ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1), (Ysh k r₂ * Xsh j r₁) := by
      calc (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), Ysh k r₂) * (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), Xsh j r₁)
          = ∑ k : J₂, ((∑ r₂ : Fin (R₂ + 1), Ysh k r₂) * ∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), Xsh j r₁) :=
            Finset.sum_mul _ _ _
        _ = ∑ k : J₂, ∑ j : J₁, ((∑ r₂ : Fin (R₂ + 1), Ysh k r₂) * ∑ r₁ : Fin (R₁ + 1), Xsh j r₁) :=
            Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        _ = ∑ j : J₁, ∑ k : J₂, ((∑ r₂ : Fin (R₂ + 1), Ysh k r₂) * ∑ r₁ : Fin (R₁ + 1), Xsh j r₁) :=
            Finset.sum_comm
        _ = ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ((∑ r₂ : Fin (R₂ + 1), Ysh k r₂) * Xsh j r₁) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        _ = ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1), (Ysh k r₂ * Xsh j r₁) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun r₁ _ => Finset.sum_mul _ _ _
    rw [hL1, hL2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hexpand]
  have hterm : ∀ (j : J₁) (k : J₂) (r₁ : Fin (R₁ + 1)) (r₂ : Fin (R₂ + 1)),
      ‖Xsh j r₁ * Ysh k r₂ - Ysh k r₂ * Xsh j r₁‖ ≤
        2 * C₁ * C₂ * b j * c k *
          Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ))) *
          Real.exp (-((lam / 2) * (r₁.val : ℝ))) *
          Real.exp (-((lam / 2) * (r₂.val : ℝ))) := by
    intro j k r₁ r₂
    by_cases hdist : r₁.val + r₂.val < siteDist (c₁ j) (c₂ k)
    · have hcomm := SupportedOn.commute_of_disjoint (hXsupp j r₁) (hYsupp k r₂)
        (disjoint_balls_of_lt_siteDist Λ hdist)
      rw [hcomm, sub_self, norm_zero]
      have := hb j; have := hc k
      positivity
    · push Not at hdist
      have h1 : ‖Xsh j r₁ * Ysh k r₂ - Ysh k r₂ * Xsh j r₁‖ ≤
          2 * ‖Xsh j r₁‖ * ‖Ysh k r₂‖ := by
        calc ‖Xsh j r₁ * Ysh k r₂ - Ysh k r₂ * Xsh j r₁‖
            ≤ ‖Xsh j r₁ * Ysh k r₂‖ + ‖Ysh k r₂ * Xsh j r₁‖ := norm_sub_le _ _
          _ ≤ ‖Xsh j r₁‖ * ‖Ysh k r₂‖ + ‖Ysh k r₂‖ * ‖Xsh j r₁‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖Xsh j r₁‖ * ‖Ysh k r₂‖ := by ring
      have h2 : 2 * ‖Xsh j r₁‖ * ‖Ysh k r₂‖ ≤
          2 * (C₁ * b j * Real.exp (-(lam * (r₁.val : ℝ)))) *
            (C₂ * c k * Real.exp (-(lam * (r₂.val : ℝ)))) := by
        have hX' : ‖Xsh j r₁‖ ≤ C₁ * b j * Real.exp (-(lam * (r₁.val : ℝ))) := hXbd j r₁
        have hY' : ‖Ysh k r₂‖ ≤ C₂ * c k * Real.exp (-(lam * (r₂.val : ℝ))) := hYbd k r₂
        calc 2 * ‖Xsh j r₁‖ * ‖Ysh k r₂‖
            ≤ 2 * (C₁ * b j * Real.exp (-(lam * (r₁.val : ℝ)))) * ‖Ysh k r₂‖ := by
              gcongr
          _ ≤ 2 * (C₁ * b j * Real.exp (-(lam * (r₁.val : ℝ)))) *
                (C₂ * c k * Real.exp (-(lam * (r₂.val : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left hY' ?_
              have := hb j; positivity
      refine (h1.trans h2).trans ?_
      have hexp_le : Real.exp (-((lam / 2) * ((r₁.val : ℝ) + (r₂.val : ℝ)))) ≤
          Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hd : (siteDist (c₁ j) (c₂ k) : ℝ) ≤ (r₁.val : ℝ) + (r₂.val : ℝ) := by
          exact_mod_cast hdist
        nlinarith
      calc 2 * (C₁ * b j * Real.exp (-(lam * (r₁.val : ℝ)))) *
              (C₂ * c k * Real.exp (-(lam * (r₂.val : ℝ))))
          = 2 * C₁ * C₂ * b j * c k *
              Real.exp (-((lam / 2) * ((r₁.val : ℝ) + (r₂.val : ℝ)))) *
              Real.exp (-((lam / 2) * (r₁.val : ℝ))) *
              Real.exp (-((lam / 2) * (r₂.val : ℝ))) := by
            have : Real.exp (-(lam * (r₁.val : ℝ))) * Real.exp (-(lam * (r₂.val : ℝ))) =
                Real.exp (-((lam / 2) * ((r₁.val : ℝ) + (r₂.val : ℝ)))) *
                  Real.exp (-((lam / 2) * (r₁.val : ℝ))) *
                  Real.exp (-((lam / 2) * (r₂.val : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; ring
            calc 2 * (C₁ * b j * Real.exp (-(lam * (r₁.val : ℝ)))) *
                    (C₂ * c k * Real.exp (-(lam * (r₂.val : ℝ))))
                = 2 * C₁ * C₂ * b j * c k *
                    (Real.exp (-(lam * (r₁.val : ℝ))) * Real.exp (-(lam * (r₂.val : ℝ)))) := by ring
              _ = _ := by rw [this]; ring
        _ ≤ 2 * C₁ * C₂ * b j * c k *
              Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ))) *
              Real.exp (-((lam / 2) * (r₁.val : ℝ))) *
              Real.exp (-((lam / 2) * (r₂.val : ℝ))) := by
            have := hb j; have := hc k
            gcongr
  have hlam2 : 0 < lam / 2 := half_pos hlam
  have hgeom1 := sum_fin_exp_neg_le hlam2 R₁
  have hgeom2 := sum_fin_exp_neg_le hlam2 R₂
  unfold opNorm
  calc ‖∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
          (Xsh j r₁ * Ysh k r₂ - Ysh k r₂ * Xsh j r₁)‖
      ≤ ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
          ‖Xsh j r₁ * Ysh k r₂ - Ysh k r₂ * Xsh j r₁‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ _ => norm_sum_le _ _)
    _ ≤ ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
          2 * C₁ * C₂ * b j * c k *
            Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ))) *
            Real.exp (-((lam / 2) * (r₁.val : ℝ))) *
            Real.exp (-((lam / 2) * (r₂.val : ℝ))) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => hterm j k r₁ r₂
    _ = (∑ j : J₁, ∑ k : J₂,
          2 * C₁ * C₂ * b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ)))) *
          (∑ r₁ : Fin (R₁ + 1), Real.exp (-((lam / 2) * (r₁.val : ℝ)))) *
          (∑ r₂ : Fin (R₂ + 1), Real.exp (-((lam / 2) * (r₂.val : ℝ)))) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        let a := 2 * C₁ * C₂ * b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ)))
        calc ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
                a * Real.exp (-((lam / 2) * (r₁.val : ℝ))) * Real.exp (-((lam / 2) * (r₂.val : ℝ)))
            = ∑ r₁ : Fin (R₁ + 1), (a * Real.exp (-((lam / 2) * (r₁.val : ℝ)))) *
                ∑ r₂ : Fin (R₂ + 1), Real.exp (-((lam / 2) * (r₂.val : ℝ))) :=
              Finset.sum_congr rfl fun r₁ _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ r₁ : Fin (R₁ + 1), a * Real.exp (-((lam / 2) * (r₁.val : ℝ)))) *
                ∑ r₂ : Fin (R₂ + 1), Real.exp (-((lam / 2) * (r₂.val : ℝ))) :=
              (Finset.sum_mul _ _ _).symm
          _ = a * (∑ r₁ : Fin (R₁ + 1), Real.exp (-((lam / 2) * (r₁.val : ℝ)))) *
                (∑ r₂ : Fin (R₂ + 1), Real.exp (-((lam / 2) * (r₂.val : ℝ)))) := by
              rw [← Finset.mul_sum]
    _ ≤ (∑ j : J₁, ∑ k : J₂,
          2 * C₁ * C₂ * b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ)))) *
          (1 / (1 - Real.exp (-(lam / 2)))) * (1 / (1 - Real.exp (-(lam / 2)))) := by
        have hSnn : 0 ≤ ∑ j : J₁, ∑ k : J₂,
            2 * C₁ * C₂ * b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ))) :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
            have := hb j; have := hc k; positivity
        have hg1nn : 0 ≤ ∑ r₁ : Fin (R₁ + 1), Real.exp (-((lam / 2) * (r₁.val : ℝ))) :=
          Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
        have hq1 : Real.exp (-(lam / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have h1q : 0 < 1 - Real.exp (-(lam / 2)) := sub_pos.mpr hq1
        calc (∑ j : J₁, ∑ k : J₂,
                2 * C₁ * C₂ * b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ)))) *
                (∑ r₁ : Fin (R₁ + 1), Real.exp (-((lam / 2) * (r₁.val : ℝ)))) *
                (∑ r₂ : Fin (R₂ + 1), Real.exp (-((lam / 2) * (r₂.val : ℝ))))
            ≤ (∑ j : J₁, ∑ k : J₂,
                2 * C₁ * C₂ * b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ)))) *
                (1 / (1 - Real.exp (-(lam / 2)))) *
                (∑ r₂ : Fin (R₂ + 1), Real.exp (-((lam / 2) * (r₂.val : ℝ)))) := by
              gcongr
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left hgeom2 (by positivity)
    _ = (2 * C₁ * C₂ / (1 - Real.exp (-(lam / 2))) ^ 2) *
          ∑ j : J₁, ∑ k : J₂,
            b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ))) := by
        have hq1 : Real.exp (-(lam / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have h1q : 1 - Real.exp (-(lam / 2)) ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
        have : ∑ j : J₁, ∑ k : J₂,
            2 * C₁ * C₂ * b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ))) =
            (2 * C₁ * C₂) * ∑ j : J₁, ∑ k : J₂,
              b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [this]
        field_simp

/-- Display (8.1): uniform commutator bound for two centered shell-weighted sums with weights
`b`, `c` and bounded center multiplicity `M` per lattice site:
`‖[X, Y]‖ ≤ C' * √(∑_j b_j²) * √(∑_k c_k²)`, with `C'` depending only on `(D, M, C, lam)`. -/
theorem eq_8_1_shell_commutator_proof (D d M : ℕ) (C lam : ℝ) (hC : 0 < C) (hlam : 0 < lam) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {Λ : Finset (Site D)} {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
        (c₁ : J₁ → Site D) (b : J₁ → ℝ) (c₂ : J₂ → Site D) (c : J₂ → ℝ)
        (X Y : Matrix (Config Λ d) (Config Λ d) ℂ),
        (∀ j, 0 ≤ b j) → (∀ k, 0 ≤ c k) →
        (∀ x : Site D, (Finset.univ.filter fun j => c₁ j = x).card ≤ M) →
        (∀ x : Site D, (Finset.univ.filter fun k => c₂ k = x).card ≤ M) →
        HasShellWeights c₁ b C lam X →
        HasShellWeights c₂ c C lam Y →
        opNorm (X * Y - Y * X) ≤
          C' * Real.sqrt (∑ j : J₁, (b j) ^ 2) * Real.sqrt (∑ k : J₂, (c k) ^ 2) := by
  have hlam2 : 0 < lam / 2 := half_pos hlam
  have hq1 : Real.exp (-(lam / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - Real.exp (-(lam / 2)) := sub_pos.mpr hq1
  let C' : ℝ := (2 * C * C / (1 - Real.exp (-(lam / 2))) ^ 2) *
    (((M : ℝ) + 1) * ((1 + Real.exp (-(lam / 2))) / (1 - Real.exp (-(lam / 2)))) ^ D)
  refine ⟨C', by positivity, ?_⟩
  intro Λ J₁ J₂ _ _ c₁ b c₂ c X Y hb hc hM₁ hM₂ hX hY
  have h1 := opNorm_comm_shellWeights_sum_le c₁ b c₂ c hC.le hC.le hlam hb hc hX hY
  have h2 := schur_siteDist_bound hlam2 c₁ b c₂ c hb hc hM₁ hM₂
  have hsqrtM : Real.sqrt (((M : ℝ) + 1) * ((M : ℝ) + 1)) = (M : ℝ) + 1 :=
    Real.sqrt_mul_self (by positivity)
  rw [hsqrtM] at h2
  refine h1.trans ?_
  calc (2 * C * C / (1 - Real.exp (-(lam / 2))) ^ 2) *
          ∑ j : J₁, ∑ k : J₂,
            b j * c k * Real.exp (-((lam / 2) * (siteDist (c₁ j) (c₂ k) : ℝ)))
      ≤ (2 * C * C / (1 - Real.exp (-(lam / 2))) ^ 2) *
          (((M : ℝ) + 1) *
            ((1 + Real.exp (-(lam / 2))) / (1 - Real.exp (-(lam / 2)))) ^ D *
            Real.sqrt (∑ j : J₁, (b j) ^ 2) * Real.sqrt (∑ k : J₂, (c k) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C' * Real.sqrt (∑ j : J₁, (b j) ^ 2) * Real.sqrt (∑ k : J₂, (c k) ^ 2) := by ring

end ShellCommutator

section MatrixAndLocalityHelpers

open MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder

/-! ### Matrix norms, Frobenius Cauchy–Schwarz, Gibbs positivity, and `tiltedZ_pos` -/

lemma opNorm_le_iff_sum_sq {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) {k : ℝ} (hk : 0 ≤ k) :
    opNorm X ≤ k ↔ ∀ v : n → ℂ, ∑ i, ‖(X *ᵥ v) i‖ ^ 2 ≤ k ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have hT : ∀ v : EuclideanSpace ℂ n, ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X v‖ ^ 2 =
      ∑ i, ‖(X *ᵥ WithLp.ofLp v) i‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (congrFun (Matrix.ofLp_toEuclideanCLM X v) i)
  unfold opNorm
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  constructor
  · intro h v
    have h1 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X (WithLp.toLp 2 v)‖ ≤
        k * ‖WithLp.toLp 2 v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, hT, EuclideanSpace.norm_sq_eq] at h2
    exact h2
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hk fun v => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg v))).mp ?_
    rw [mul_pow, hT, EuclideanSpace.norm_sq_eq]
    exact h (WithLp.ofLp v)

lemma trace_conjTranspose_mul_self_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) :
    (Xᴴ * X).trace.re = ∑ i : n, ∑ j : n, ‖X i j‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Complex.conj_mul' (X i j)
  rw [← Complex.ofReal_pow] at h
  change ((starRingEnd ℂ) (X i j) * X i j).re = ‖X i j‖ ^ 2
  rw [h, Complex.ofReal_re]

lemma trace_conjTranspose_mul_self_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : 0 ≤ (Xᴴ * X).trace.re := by
  rw [trace_conjTranspose_mul_self_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    0 ≤ hsNorm X :=
  Real.sqrt_nonneg _

lemma hsNorm_sq {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    (hsNorm X) ^ 2 = (Xᴴ * X).trace.re :=
  Real.sq_sqrt (trace_conjTranspose_mul_self_nonneg X)

lemma opNorm_le_hsNorm {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    opNorm X ≤ hsNorm X := by
  rw [opNorm_le_iff_sum_sq X (hsNorm_nonneg X), hsNorm_sq, trace_conjTranspose_mul_self_eq_sum]
  intro v
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ‖(X *ᵥ v) i‖ ^ 2
      = ‖∑ j : n, X i j * v j‖ ^ 2 := rfl
    _ ≤ (∑ j : n, ‖X i j * v j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ j : n, ‖X i j‖ * ‖v j‖) ^ 2 := by simp_rw [norm_mul]
    _ ≤ (∑ j : n, ‖X i j‖ ^ 2) * (∑ j : n, ‖v j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma cauchy_schwarz_hs_trace {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) :
    ‖(Xᴴ * Y).trace‖ ≤ hsNorm X * hsNorm Y := by
  have h1 : ‖(Xᴴ * Y).trace‖ ≤ ∑ p : n × n, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_star]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
  have hX : ∑ p : n × n, ‖X p.1 p.2‖ ^ 2 = (hsNorm X) ^ 2 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← trace_conjTranspose_mul_self_eq_sum, hsNorm_sq]
  have hY : ∑ p : n × n, ‖Y p.1 p.2‖ ^ 2 = (hsNorm Y) ^ 2 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← trace_conjTranspose_mul_self_eq_sum, hsNorm_sq]
  rw [hX, hY, ← mul_pow] at hCS
  have hRHS_nn : 0 ≤ hsNorm X * hsNorm Y := mul_nonneg (hsNorm_nonneg X) (hsNorm_nonneg Y)
  have h2 : ∑ p : n × n, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ ≤ hsNorm X * hsNorm Y := by
    have hSnn : 0 ≤ ∑ p : n × n, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact (sq_le_sq₀ hSnn hRHS_nn).mp hCS
  exact h1.trans h2

lemma opNorm_hermPart_le {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    opNorm (hermPart X) ≤ opNorm X := by
  unfold hermPart opNorm
  calc ‖(1 / 2 : ℂ) • (X + Xᴴ)‖
      = ‖(1 / 2 : ℂ)‖ * ‖X + Xᴴ‖ := norm_smul _ _
    _ ≤ (1 / 2 : ℝ) * (‖X‖ + ‖Xᴴ‖) := by
        have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
        rw [h12]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖X‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

lemma isHermitian_hermPart {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (hermPart X).IsHermitian := by
  unfold hermPart
  change ((1 / 2 : ℂ) • (X + Xᴴ))ᴴ = (1 / 2 : ℂ) • (X + Xᴴ)
  simp [conjTranspose_smul, conjTranspose_add, add_comm]

lemma posSemidef_opNorm_sub_add_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (((opNorm H : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H).PosSemidef ∧
    (((opNorm H : ℝ) : ℂ) • (1 : Matrix n n ℂ) + H).PosSemidef := by
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hH_spec : H = U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, U, Function.comp_def, star_eq_conjTranspose]
  have heig_le : ∀ i : n, |hH.eigenvalues i| ≤ opNorm H := by
    intro i
    let v : n → ℂ := fun k => U k i
    have hv_norm : ∑ k : n, ‖v k‖ ^ 2 = 1 := by
      have h1 := congrFun (congrFun hUstarU i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have h2 : ((∑ k : n, ‖v k‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum, ← h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_apply]
        have hc := Complex.conj_mul' (U k i)
        rw [← Complex.ofReal_pow] at hc
        exact hc.symm
      exact Complex.ofReal_injective (by simpa using h2)
    have hHv : H *ᵥ v = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
      have hUv : Uᴴ *ᵥ v = (Pi.single i (1 : ℂ) : n → ℂ) := by
        funext j
        change (Uᴴ * U) j i = (Pi.single i (1 : ℂ) : n → ℂ) j
        rw [hUstarU, Matrix.one_apply]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      calc H *ᵥ v
          = (U * diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * Uᴴ) *ᵥ v := by
            rw [← hH_spec]
        _ = U *ᵥ (diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
            rw [hUv]
            have hdv : diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) *ᵥ
                (Pi.single i (1 : ℂ) : n → ℂ) =
                ((hH.eigenvalues i : ℝ) : ℂ) • (Pi.single i (1 : ℂ) : n → ℂ) := by
              funext j
              simp only [mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji]
            rw [hdv, Matrix.mulVec_smul]
            congr 1
            funext k
            simp [Matrix.mulVec, dotProduct, Pi.single_apply, v]
    have hbd := (opNorm_le_iff_sum_sq H (norm_nonneg H)).mp le_rfl v
    rw [hHv, hv_norm, mul_one] at hbd
    have hbd' : |hH.eigenvalues i| ^ 2 ≤ (opNorm H) ^ 2 := by
      calc |hH.eigenvalues i| ^ 2 = |hH.eigenvalues i| ^ 2 * ∑ k : n, ‖v k‖ ^ 2 := by
            rw [hv_norm, mul_one]
        _ = ∑ k : n, ‖(((hH.eigenvalues i : ℝ) : ℂ) • v) k‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Pi.smul_apply, mul_pow]
        _ ≤ (opNorm H) ^ 2 := hbd
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg H)).mp hbd'
  have hone : (((opNorm H : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
      U * diagonal (fun _ : n => ((opNorm H : ℝ) : ℂ)) * Uᴴ := by
    have hdiag : diagonal (fun _ : n => ((opNorm H : ℝ) : ℂ)) =
        ((opNorm H : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  constructor
  · have heq : (((opNorm H : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H) =
        U * diagonal (fun i => ((opNorm H - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => arg 1; rw [hone]
      conv_lhs => arg 2; rw [hH_spec]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1; ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [heq]
    refine (posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr ?_).mul_mul_conjTranspose_same U
    linarith [(abs_le.mp (heig_le i)).2]
  · have heq : (((opNorm H : ℝ) : ℂ) • (1 : Matrix n n ℂ) + H) =
        U * diagonal (fun i => ((opNorm H + hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => arg 1; rw [hone]
      conv_lhs => arg 2; rw [hH_spec]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 1; congr 1; ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [heq]
    refine (posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr ?_).mul_mul_conjTranspose_same U
    linarith [(abs_le.mp (heig_le i)).1]

lemma abs_trace_psd_mul_herm_le {n : Type*} [Fintype n] [DecidableEq n]
    {γ H : Matrix n n ℂ} (hγ : γ.PosSemidef) (hH : H.IsHermitian) :
    |(γ * H).trace.re| ≤ opNorm H * γ.trace.re := by
  rcases posSemidef_opNorm_sub_add_of_isHermitian hH with ⟨hsub, hadd⟩
  have h1 := p1_tr_prod_nonneg hγ hsub
  have h2 := p1_tr_prod_nonneg hγ hadd
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add,
    trace_smul, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, smul_eq_mul] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_trace_conj_herm_le {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    |(Xᴴ * H * X).trace.re| ≤ opNorm H * (Xᴴ * X).trace.re := by
  have hcyc : (Xᴴ * H * X).trace = ((X * Xᴴ) * H).trace := by
    calc (Xᴴ * H * X).trace = (Xᴴ * (H * X)).trace := by rw [Matrix.mul_assoc]
      _ = ((H * X) * Xᴴ).trace := trace_mul_comm _ _
      _ = (H * (X * Xᴴ)).trace := by rw [Matrix.mul_assoc]
      _ = ((X * Xᴴ) * H).trace := trace_mul_comm _ _
  have htr : (X * Xᴴ).trace = (Xᴴ * X).trace := trace_mul_comm X Xᴴ
  have hpsd : (X * Xᴴ).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self Xᴴ
  have hbd := abs_trace_psd_mul_herm_le hpsd hH
  rwa [← hcyc, htr] at hbd

lemma abs_trace_psd_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {γ : Matrix n n ℂ} (hγ : γ.PosSemidef) (M : Matrix n n ℂ) :
    ‖(γ * M).trace‖ ≤ opNorm M * γ.trace.re := by
  let S := CFC.sqrt γ
  have hS_herm : S.IsHermitian := (CFC.sqrt_nonneg γ).posSemidef.isHermitian
  have hγ_nn' : (0 : Matrix n n ℂ) ≤ γ := hγ.nonneg
  have hSS : S * S = γ := CFC.sqrt_mul_sqrt_self γ
  have hStr : (Sᴴ * S).trace.re = γ.trace.re := by rw [hS_herm.eq, hSS]
  have hγ_nn : 0 ≤ γ.trace.re := by rw [← hStr]; exact trace_conjTranspose_mul_self_nonneg S
  have heq : (γ * M).trace = (Sᴴ * (S * M)).trace := by
    rw [hS_herm.eq, ← Matrix.mul_assoc, hSS]
  rw [heq]
  refine (cauchy_schwarz_hs_trace S (S * M)).trans ?_
  have hS_hs : hsNorm S = Real.sqrt γ.trace.re := by unfold hsNorm; rw [hStr]
  have hSM_hs : hsNorm (S * M) ≤ opNorm M * Real.sqrt γ.trace.re := by
    have hsq : (hsNorm (S * M)) ^ 2 ≤ (opNorm M * Real.sqrt γ.trace.re) ^ 2 := by
      rw [hsNorm_sq]
      have hcyc : ((S * M)ᴴ * (S * M)).trace.re = (γ * (M * Mᴴ)).trace.re := by
        have h1 : ((S * M)ᴴ * (S * M)).trace = (γ * (M * Mᴴ)).trace := by
          calc ((S * M)ᴴ * (S * M)).trace
              = (Mᴴ * (Sᴴ * S) * M).trace := by simp [conjTranspose_mul, Matrix.mul_assoc]
            _ = (Mᴴ * γ * M).trace := by rw [hS_herm.eq, hSS]
            _ = (γ * (M * Mᴴ)).trace := by rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
        rw [h1]
      rw [hcyc]
      have hMM_herm : (M * Mᴴ).IsHermitian := by
        simpa using isHermitian_conjTranspose_mul_self Mᴴ
      have hbd := (le_abs_self _).trans (abs_trace_psd_mul_herm_le hγ hMM_herm)
      have hnorm : opNorm (M * Mᴴ) ≤ (opNorm M) ^ 2 := by
        unfold opNorm
        calc ‖M * Mᴴ‖ ≤ ‖M‖ * ‖Mᴴ‖ := norm_mul_le _ _
          _ = ‖M‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
      calc (γ * (M * Mᴴ)).trace.re
          ≤ opNorm (M * Mᴴ) * γ.trace.re := hbd
        _ ≤ (opNorm M) ^ 2 * γ.trace.re := mul_le_mul_of_nonneg_right hnorm hγ_nn
        _ = (opNorm M * Real.sqrt γ.trace.re) ^ 2 := by rw [mul_pow, Real.sq_sqrt hγ_nn]
    exact (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (norm_nonneg M) (Real.sqrt_nonneg _))).mp hsq
  calc hsNorm S * hsNorm (S * M)
      ≤ Real.sqrt γ.trace.re * (opNorm M * Real.sqrt γ.trace.re) := by
        rw [hS_hs]
        exact mul_le_mul_of_nonneg_left hSM_hs (Real.sqrt_nonneg _)
    _ = opNorm M * (Real.sqrt γ.trace.re * Real.sqrt γ.trace.re) := by ring
    _ = opNorm M * γ.trace.re := by rw [Real.mul_self_sqrt hγ_nn]

lemma exp_real_smul_spectral_pub {n : Type*} [Fintype n] [DecidableEq n]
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

lemma exp_real_smul_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (τ : ℝ) :
    (NormedSpace.exp (((τ : ℝ) : ℂ) • A)).PosDef := by
  rw [exp_real_smul_spectral_pub hA τ]
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hinj : Function.Injective Uᴴ.mulVec := by
    intro x y hxy
    have h1 : U *ᵥ (Uᴴ *ᵥ x) = U *ᵥ (Uᴴ *ᵥ y) := congrArg U.mulVec hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  have hdiag : (diagonal fun i => ((Real.exp (τ * hA.eigenvalues i) : ℝ) : ℂ)).PosDef :=
    posDef_diagonal_iff.mpr fun i => Complex.zero_lt_real.mpr (Real.exp_pos _)
  have hpd := hdiag.conjTranspose_mul_mul_same (B := Uᴴ) hinj
  simpa [U, conjTranspose_conjTranspose] using hpd

lemma gibbsPartition_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    0 < gibbsPartition H := by
  unfold gibbsPartition
  have hneg : -H = (((-1 : ℝ) : ℂ) • H) := by simp
  rw [hneg, exp_real_smul_spectral_pub hH (-1)]
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have htr : (U * diagonal (fun i => ((Real.exp (-1 * hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ).trace =
      (diagonal (fun i => ((Real.exp (-1 * hH.eigenvalues i) : ℝ) : ℂ))).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hUstarU, Matrix.one_mul]
  rw [htr, trace_diagonal, Complex.re_sum]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  simp only [Complex.ofReal_re]
  exact Real.exp_pos _

lemma gibbsState_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (gibbsState H).PosDef := by
  unfold gibbsState
  have hZ : 0 < (gibbsPartition H)⁻¹ := inv_pos.mpr (gibbsPartition_pos hH)
  have hneg : -H = (((-1 : ℝ) : ℂ) • H) := by simp
  rw [hneg]
  have hpd := exp_real_smul_posDef hH (-1)
  change ((gibbsPartition H)⁻¹ : ℝ) • NormedSpace.exp (((-1 : ℝ) : ℂ) • H) |>.PosDef
  exact hpd.smul hZ

lemma gibbsState_isState {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    IsState (gibbsState H) := by
  refine ⟨(gibbsState_posDef hH).posSemidef, ?_⟩
  unfold gibbsState
  rw [trace_smul, smul_eq_mul]
  have hZ := gibbsPartition_pos hH
  have hre : (NormedSpace.exp (-H)).trace = ((gibbsPartition H : ℝ) : ℂ) := by
    have hneg : -H = (((-1 : ℝ) : ℂ) • H) := by simp
    have hherm : (NormedSpace.exp (-H)).IsHermitian := by
      rw [hneg]
      exact (exp_real_smul_posDef hH (-1)).isHermitian
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im]
      have htr_conj : star (NormedSpace.exp (-H)).trace = (NormedSpace.exp (-H)).trace := by
        rw [← trace_conjTranspose, hherm.eq]
      exact Complex.conj_eq_iff_im.mp htr_conj
  rw [hre, ← Complex.ofReal_mul, inv_mul_cancel₀ hZ.ne', Complex.ofReal_one]

lemma psdSqrt_gibbsState_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    psdSqrt (gibbsState H) =
      (((Real.sqrt (gibbsPartition H))⁻¹ : ℝ) : ℂ) •
        NormedSpace.exp ((((-1 / 2 : ℝ)) : ℂ) • H) := by
  have hZ : 0 < gibbsPartition H := gibbsPartition_pos hH
  have hgs_pd := gibbsState_posDef hH
  let Ω₀ : Matrix n n ℂ :=
    (((Real.sqrt (gibbsPartition H))⁻¹ : ℝ) : ℂ) •
      NormedSpace.exp ((((-1 / 2 : ℝ)) : ℂ) • H)
  have hΩ₀_pd : Ω₀.PosDef := by
    have hc : 0 < (Real.sqrt (gibbsPartition H))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hZ)
    have hpd0 := (exp_real_smul_posDef hH (-1 / 2)).smul hc
    have hsm : ((Real.sqrt (gibbsPartition H))⁻¹ : ℝ) •
        NormedSpace.exp ((((-1 / 2 : ℝ)) : ℂ) • H) = Ω₀ := by
      ext i j; simp [Ω₀, Complex.real_smul]
    rwa [hsm] at hpd0
  have hsq : Ω₀ * Ω₀ = gibbsState H := by
    dsimp only [Ω₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hZ.le]
    have hcomm : Commute ((((-1 / 2 : ℝ)) : ℂ) • H) ((((-1 / 2 : ℝ)) : ℂ) • H) := Commute.refl _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    have hsum : ((((-1 / 2 : ℝ)) : ℂ) + (((-1 / 2 : ℝ)) : ℂ)) • H = -H := by
      have : (((-1 / 2 : ℝ)) : ℂ) + (((-1 / 2 : ℝ)) : ℂ) = (-1 : ℂ) := by push_cast; ring
      rw [this, neg_one_smul]
    rw [hsum]
    rfl
  have h1 : (0 : Matrix n n ℂ) ≤ gibbsState H := hgs_pd.posSemidef.nonneg
  have h2 : (0 : Matrix n n ℂ) ≤ Ω₀ := hΩ₀_pd.posSemidef.nonneg
  rw [p1_sqrt hgs_pd.posSemidef]
  exact (CFC.sqrt_eq_iff (gibbsState H) Ω₀ h1 h2).mpr hsq

lemma psdSqrt_gibbsState_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (psdSqrt (gibbsState H)).PosDef := by
  rw [psdSqrt_gibbsState_eq hH]
  have hc : 0 < (Real.sqrt (gibbsPartition H))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (gibbsPartition_pos hH))
  have hpd0 := (exp_real_smul_posDef hH (-1 / 2)).smul hc
  have hsm : ((Real.sqrt (gibbsPartition H))⁻¹ : ℝ) •
      NormedSpace.exp ((((-1 / 2 : ℝ)) : ℂ) • H) =
      (((Real.sqrt (gibbsPartition H))⁻¹ : ℝ) : ℂ) •
        NormedSpace.exp ((((-1 / 2 : ℝ)) : ℂ) • H) := by
    ext i j; simp [Complex.real_smul]
  rwa [hsm] at hpd0

lemma psdSqrt_gibbsState_mul_self {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    psdSqrt (gibbsState H) * (psdSqrt (gibbsState H))ᴴ = gibbsState H := by
  have hpd := psdSqrt_gibbsState_posDef hH
  have hgs : (0 : Matrix n n ℂ) ≤ gibbsState H := (gibbsState_posDef hH).posSemidef.nonneg
  rw [hpd.isHermitian.eq, p1_sqrt (gibbsState_posDef hH).posSemidef]
  exact CFC.sqrt_mul_sqrt_self _

/-- Strict positivity `0 < tiltedZ ρ₀ A t` for `ρ₀ = F * gibbsState H * Fᴴ` with `IsUnit F` and
Hermitian `H`, `A`. -/
theorem tiltedZ_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H A F : Matrix n n ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian) (hF : IsUnit F) (t : ℝ) :
    0 < tiltedZ (F * gibbsState H * Fᴴ) A t := by
  let ρ₀ := F * gibbsState H * Fᴴ
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hFmul_inv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F hFdet
  have hinj : Function.Injective Fᴴ.mulVec := by
    intro x y hxy
    have h1 : (F⁻¹)ᴴ *ᵥ (Fᴴ *ᵥ x) = (F⁻¹)ᴴ *ᵥ (Fᴴ *ᵥ y) := congrArg (F⁻¹)ᴴ.mulVec hxy
    have hmul : (F⁻¹)ᴴ * Fᴴ = 1 := by rw [← conjTranspose_mul, hFmul_inv, conjTranspose_one]
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  have hρ₀_pd : ρ₀.PosDef := by
    have h1 := (gibbsState_posDef hH).conjTranspose_mul_mul_same (B := Fᴴ) hinj
    simpa [ρ₀, conjTranspose_conjTranspose] using h1
  unfold tiltedZ
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hinjU : Function.Injective U.mulVec := by
    intro x y hxy
    have h1 : Uᴴ *ᵥ (U *ᵥ x) = Uᴴ *ᵥ (U *ᵥ y) := congrArg Uᴴ.mulVec hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUstarU, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  have hUρ_pd : (Uᴴ * ρ₀ * U).PosDef := hρ₀_pd.conjTranspose_mul_mul_same hinjU
  rw [exp_real_smul_spectral_pub hA t]
  have htr : (ρ₀ * (U * diagonal (fun i => ((Real.exp (t * hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ)).trace =
      ((Uᴴ * ρ₀ * U) * diagonal (fun i => ((Real.exp (t * hA.eigenvalues i) : ℝ) : ℂ))).trace := by
    rw [← Matrix.mul_assoc ρ₀, trace_mul_comm]
    dsimp only [ρ₀]
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  simp only [diag_apply, mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_pos (Complex.pos_iff.mp (hUρ_pd.diag_pos (i := i))).1 (Real.exp_pos _)

lemma hsNorm_tiltedPsi_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (ρ₀ A F Ω : Matrix n n ℂ) (hA : A.IsHermitian) (hρ₀ : ρ₀ = F * (Ω * Ωᴴ) * Fᴴ)
    (t : ℝ) (hZ : 0 < tiltedZ ρ₀ A t) :
    hsNorm (tiltedPsi ρ₀ A F Ω t) = 1 := by
  unfold hsNorm
  rw [trace_mul_comm]
  have hE_herm : (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)))ᴴ =
      NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) :=
    (exp_real_smul_posDef hA (t / 2)).isHermitian.eq
  have hE_sq : NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) *
      NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) =
      NormedSpace.exp (((t : ℝ) : ℂ) • A) := by
    have hcomm : Commute ((((t / 2 : ℝ) : ℂ) • A)) ((((t / 2 : ℝ) : ℂ) • A)) := Commute.refl _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    congr 1; rw [← Complex.ofReal_add, add_halves]
  have hγ : tiltedPsi ρ₀ A F Ω t * (tiltedPsi ρ₀ A F Ω t)ᴴ =
      (((tiltedZ ρ₀ A t)⁻¹ : ℝ) : ℂ) •
        (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * ρ₀ *
          NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A))) := by
    unfold tiltedPsi tiltedJ
    simp only [conjTranspose_smul, conjTranspose_mul, hE_herm, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← mul_inv, Real.mul_self_sqrt hZ.le, hρ₀]
    simp [Matrix.mul_assoc]
  rw [hγ, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hcyc : (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * ρ₀ *
      NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A))).trace =
      (ρ₀ * NormedSpace.exp (((t : ℝ) : ℂ) • A)).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hE_sq, trace_mul_comm]
  rw [hcyc]
  change Real.sqrt ((tiltedZ ρ₀ A t)⁻¹ * tiltedZ ρ₀ A t) = 1
  rw [inv_mul_cancel₀ hZ.ne', Real.sqrt_one]

/-- Exact identity `Ω⁻¹ (G - erf(σ ad_H) G) Ω = exp(ad_H / 2) erfc(σ ad_H) G` for
`Ω = psdSqrt (gibbsState H)`. -/
theorem omega_inv_conj_eq_expErfcAdH {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (σ : ℝ) (G : Matrix n n ℂ) :
    let Ω := psdSqrt (gibbsState H)
    Ω⁻¹ * (G - erfAdH hH σ G) * Ω = expErfcAdH hH σ G := by
  intro Ω
  have hZ : 0 < gibbsPartition H := gibbsPartition_pos hH
  have hsz : 0 < Real.sqrt (gibbsPartition H) := Real.sqrt_pos.mpr hZ
  have hΩ : Ω = (((Real.sqrt (gibbsPartition H))⁻¹ : ℝ) : ℂ) •
      NormedSpace.exp ((((-1 / 2 : ℝ)) : ℂ) • H) := psdSqrt_gibbsState_eq hH
  let Ω_inv : Matrix n n ℂ :=
    ((Real.sqrt (gibbsPartition H) : ℝ) : ℂ) • NormedSpace.exp ((((1 / 2 : ℝ)) : ℂ) • H)
  have hΩ_inv : Ω⁻¹ = Ω_inv := by
    apply Matrix.inv_eq_right_inv
    rw [hΩ]
    dsimp only [Ω_inv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hsz.ne', Complex.ofReal_one, one_smul]
    have hcomm : Commute ((((-1 / 2 : ℝ)) : ℂ) • H) ((((1 / 2 : ℝ)) : ℂ) • H) :=
      (Commute.refl H).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    have : (((-1 / 2 : ℝ)) : ℂ) + (((1 / 2 : ℝ)) : ℂ) = 0 := by push_cast; ring
    rw [this, zero_smul, NormedSpace.exp_zero]
  have hconj : Ω⁻¹ * (G - erfAdH hH σ G) * Ω =
      NormedSpace.exp ((((1 / 2 : ℝ)) : ℂ) • H) * (G - erfAdH hH σ G) *
        NormedSpace.exp ((((-1 / 2 : ℝ)) : ℂ) • H) := by
    rw [hΩ_inv, hΩ]
    dsimp only [Ω_inv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hsz.ne', Complex.ofReal_one, one_smul]
  rw [hconj, exp_real_smul_spectral_pub hH (1 / 2), exp_real_smul_spectral_pub hH (-1 / 2)]
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let d₁ : n → ℂ := fun i => ((Real.exp (1 / 2 * hH.eigenvalues i) : ℝ) : ℂ)
  let d₂ : n → ℂ := fun i => ((Real.exp (-1 / 2 * hH.eigenvalues i) : ℝ) : ℂ)
  unfold erfAdH expErfcAdH spectralMult
  dsimp only
  have hG : G = U * (Uᴴ * G * U) * Uᴴ := by
    calc G = 1 * G * 1 := by simp
      _ = (U * Uᴴ) * G * (U * Uᴴ) := by rw [hUU]
      _ = U * (Uᴴ * G * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs =>
    arg 1; arg 2; arg 1; rw [hG]
  change (U * diagonal d₁ * Uᴴ) *
      (U * (Uᴴ * G * U) * Uᴴ -
        U * (Matrix.of fun a b => ((realErf (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ) *
          (Uᴴ * G * U) a b) * Uᴴ) *
      (U * diagonal d₂ * Uᴴ) =
    U * (Matrix.of fun a b =>
      ((Real.exp ((hH.eigenvalues a - hH.eigenvalues b) / 2) *
        realErfc (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ) * (Uᴴ * G * U) a b) * Uᴴ
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hsimp : ∀ M : Matrix n n ℂ,
      (U * diagonal d₁ * Uᴴ) * (U * M * Uᴴ) * (U * diagonal d₂ * Uᴴ) =
      U * (diagonal d₁ * M * diagonal d₂) * Uᴴ := by
    intro M
    calc (U * diagonal d₁ * Uᴴ) * (U * M * Uᴴ) * (U * diagonal d₂ * Uᴴ)
        = U * (diagonal d₁ * ((Uᴴ * U) * M * ((Uᴴ * U) * diagonal d₂))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal d₁ * M * diagonal d₂) * Uᴴ := by
          rw [hUstarU, Matrix.one_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [hsimp]
  congr 1; congr 1
  ext a b
  simp only [diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.of_apply, realErfc,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  have hexp : Real.exp (1 / 2 * hH.eigenvalues a) * Real.exp (-1 / 2 * hH.eigenvalues b) =
      Real.exp ((hH.eigenvalues a - hH.eigenvalues b) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexpC : ((Real.exp (1 / 2 * hH.eigenvalues a) : ℝ) : ℂ) *
      ((Real.exp (-1 / 2 * hH.eigenvalues b) : ℝ) : ℂ) =
      ((Real.exp ((hH.eigenvalues a - hH.eigenvalues b) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hexp]
  calc ((Real.exp (1 / 2 * hH.eigenvalues a) : ℝ) : ℂ) *
        ((Uᴴ * G * U) a b -
          ((realErf (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ) * (Uᴴ * G * U) a b) *
        ((Real.exp (-1 / 2 * hH.eigenvalues b) : ℝ) : ℂ)
      = (((Real.exp (1 / 2 * hH.eigenvalues a) : ℝ) : ℂ) *
          ((Real.exp (-1 / 2 * hH.eigenvalues b) : ℝ) : ℂ)) *
        (1 - ((realErf (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ)) *
        (Uᴴ * G * U) a b := by ring
    _ = _ := by rw [hexpC]

/-! ### Conditional expectation `condExp`, canonical telescoping shells `canonShell`, and Bochner integral shell bounds -/

/-- Splice configuration `p` inside `S` with environment configuration `η` on `Λ \ S`. -/
def spliceCfg {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (p : Config Λ d) (η : Config (Λ \ S) d) : Config Λ d :=
  fun x => if hx : x.1 ∈ S then p x else η ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩

/-- Normalized partial-trace conditional expectation onto `S ⊆ Λ`. -/
noncomputable def condExp {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) : Matrix (Config Λ d) (Config Λ d) ℂ :=
  fun p q =>
    if ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x then
      (((d ^ (Λ \ S).card : ℕ) : ℂ)⁻¹) *
        ∑ η : Config (Λ \ S) d, X (spliceCfg S p η) (spliceCfg S q η)
    else 0

lemma condExp_zero {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D)) :
    condExp S (0 : Matrix (Config Λ d) (Config Λ d) ℂ) = 0 := by
  ext p q; simp [condExp]

lemma condExp_add {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (X Y : Matrix (Config Λ d) (Config Λ d) ℂ) :
    condExp S (X + Y) = condExp S X + condExp S Y := by
  ext p q
  simp only [condExp, Matrix.add_apply]
  split_ifs
  · rw [Finset.sum_add_distrib, mul_add]
  · simp

lemma condExp_smul {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (c : ℂ) (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    condExp S (c • X) = c • condExp S X := by
  ext p q
  simp only [condExp, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← Finset.mul_sum]; ring
  · ring

lemma condExp_sub {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (X Y : Matrix (Config Λ d) (Config Λ d) ℂ) :
    condExp S (X - Y) = condExp S X - condExp S Y := by
  rw [sub_eq_add_neg, condExp_add, show -Y = (-1 : ℂ) • Y by simp, condExp_smul]
  simp [sub_eq_add_neg]

lemma condExp_sum {D d : ℕ} {Λ : Finset (Site D)} {ι : Type*} (s : Finset ι)
    (S : Finset (Site D)) (f : ι → Matrix (Config Λ d) (Config Λ d) ℂ) :
    condExp S (∑ i ∈ s, f i) = ∑ i ∈ s, condExp S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, condExp_add, ih, Finset.sum_insert ha]

lemma condExp_conjTranspose {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    (condExp S X)ᴴ = condExp S Xᴴ := by
  ext p q
  simp only [conjTranspose_apply, condExp]
  have hiff : (∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → q x = p x) ↔
      (∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x) :=
    ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩
  by_cases h : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [ite_true (hiff.mpr h), ite_true h, star_mul', star_inv₀, star_natCast, star_sum]
  · rw [ite_false (mt hiff.mp h), ite_false h, star_zero]

lemma condExp_isHermitian {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    {X : Matrix (Config Λ d) (Config Λ d) ℂ} (hX : X.IsHermitian) :
    (condExp S X).IsHermitian := by
  change (condExp S X)ᴴ = condExp S X
  rw [condExp_conjTranspose, hX.eq]

lemma supportedOn_condExp {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    SupportedOn S (condExp S X) := by
  let liftLoc : Config (S ∩ Λ) d → Config (Λ \ S) d → Config Λ d := fun p₀ η x =>
    if hx : x.1 ∈ S then p₀ ⟨x.1, Finset.mem_inter.mpr ⟨hx, x.2⟩⟩
    else η ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  refine ⟨fun p₀ q₀ => (((d ^ (Λ \ S).card : ℕ) : ℂ)⁻¹) *
      ∑ η : Config (Λ \ S) d, X (liftLoc p₀ η) (liftLoc q₀ η), fun p q => ?_⟩
  unfold condExp
  by_cases h : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [ite_true h, ite_true h]
    have hp : ∀ η, spliceCfg S p η = liftLoc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) η := by
      intro η; funext x; unfold spliceCfg liftLoc; split_ifs <;> rfl
    have hq : ∀ η, spliceCfg S q η = liftLoc (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) η := by
      intro η; funext x; unfold spliceCfg liftLoc; split_ifs <;> rfl
    simp_rw [hp, hq]
  · rw [ite_false h, ite_false h]

lemma condExp_eq_self_of_supportedOn {D d : ℕ} {Λ : Finset (Site D)} (hd : 0 < d)
    {S : Finset (Site D)} {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : SupportedOn S X) :
    condExp S X = X := by
  rcases hX with ⟨X_loc, hX_loc⟩
  ext p q
  unfold condExp
  rw [hX_loc p q]
  by_cases h : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [ite_true h, ite_true h]
    have hconst : ∀ η : Config (Λ \ S) d,
        X (spliceCfg S p η) (spliceCfg S q η) =
          X_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
                (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
      intro η
      have h1 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S →
          spliceCfg S p η x = spliceCfg S q η x := by
        intro x hx; simp [spliceCfg, hx]
      rw [hX_loc (spliceCfg S p η) (spliceCfg S q η), ite_true h1]
      congr 1 <;> (funext y; have hyS : y.1 ∈ S := (Finset.mem_inter.mp y.2).1; simp [spliceCfg, hyS])
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hne : ((d ^ (Λ \ S).card : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hd))
    rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · rw [ite_false h, ite_false h]

lemma condExp_univ_eq_self {D d : ℕ} {Λ : Finset (Site D)} (hd : 0 < d)
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    condExp Λ X = X := by
  refine condExp_eq_self_of_supportedOn hd ?_
  refine ⟨fun p₀ q₀ =>
      X (fun x => p₀ ⟨x.1, Finset.mem_inter.mpr ⟨x.2, x.2⟩⟩)
        (fun x => q₀ ⟨x.1, Finset.mem_inter.mpr ⟨x.2, x.2⟩⟩), fun p q => ?_⟩
  have hall : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ Λ → p x = q x :=
    fun x hx => absurd x.2 hx
  rw [ite_true hall]

lemma SupportedOn.condExp_of_supportedOn {D d : ℕ} {Λ : Finset (Site D)}
    (S : Finset (Site D)) {T : Finset (Site D)}
    {X : Matrix (Config Λ d) (Config Λ d) ℂ} (hX : SupportedOn T X) :
    SupportedOn T (condExp S X) := by
  rcases hX with ⟨T_loc, hT_loc⟩
  apply SupportedOn.mono (S₁ := S ∩ T) Finset.inter_subset_right
  let liftST : Config ((S ∩ T) ∩ Λ) d → Config (Λ \ S) d → Config (T ∩ Λ) d :=
    fun p₀ η y =>
      if hyS : y.1 ∈ S then
        p₀ ⟨y.1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hyS, (Finset.mem_inter.mp y.2).1⟩,
          (Finset.mem_inter.mp y.2).2⟩⟩
      else
        η ⟨y.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp y.2).2, hyS⟩⟩
  refine ⟨fun p₀ q₀ => (((d ^ (Λ \ S).card : ℕ) : ℂ)⁻¹) *
      ∑ η : Config (Λ \ S) d, T_loc (liftST p₀ η) (liftST q₀ η), fun p q => ?_⟩
  unfold condExp
  by_cases hST : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S ∩ T → p x = q x
  · have hS : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x :=
      fun x hx => hST x (fun hxST => hx (Finset.mem_inter.mp hxST).1)
    rw [ite_true hS, ite_true hST]
    congr 1
    refine Finset.sum_congr rfl fun η _ => ?_
    have hT : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ T →
        spliceCfg S p η x = spliceCfg S q η x := by
      intro x hxT
      by_cases hxS : x.1 ∈ S
      · have hxST : x.1 ∉ S ∩ T := fun hmem => hxT (Finset.mem_inter.mp hmem).2
        simp [spliceCfg, hxS, hST x hxST]
      · simp [spliceCfg, hxS]
    rw [hT_loc (spliceCfg S p η) (spliceCfg S q η), ite_true hT]
    have ha : (fun y : {y // y ∈ T ∩ Λ} =>
        spliceCfg S p η ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) =
        liftST (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) η := by
      funext y; unfold spliceCfg liftST; by_cases hyS : y.1 ∈ S <;> simp [hyS]
    have hb : (fun y : {y // y ∈ T ∩ Λ} =>
        spliceCfg S q η ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) =
        liftST (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) η := by
      funext y; unfold spliceCfg liftST; by_cases hyS : y.1 ∈ S <;> simp [hyS]
    rw [ha, hb]
  · rw [ite_false hST]
    by_cases hS : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
    · rw [ite_true hS]
      push Not at hST
      rcases hST with ⟨x, hxST, hpxq⟩
      have hxS : x.1 ∈ S := by
        by_contra hnotS; exact hpxq (hS x hnotS)
      have hxT : x.1 ∉ T := fun hxT => hxST (Finset.mem_inter.mpr ⟨hxS, hxT⟩)
      have hsum0 : ∑ η : Config (Λ \ S) d, X (spliceCfg S p η) (spliceCfg S q η) = 0 := by
        apply Finset.sum_eq_zero; intro η _
        have hnotT : ¬ ∀ z : {z : Site D // z ∈ Λ}, z.1 ∉ T →
            spliceCfg S p η z = spliceCfg S q η z := by
          intro hall
          have := hall x hxT
          simp [spliceCfg, hxS] at this
          exact hpxq this
        rw [hT_loc (spliceCfg S p η) (spliceCfg S q η), ite_false hnotT]
      rw [hsum0, mul_zero]
    · rw [ite_false hS]

/-- Split `Config Λ d` into configurations inside `S ∩ Λ` and outside `Λ \ S`. -/
def equivSplitCfg {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D)) :
    Config Λ d ≃ Config (S ∩ Λ) d × Config (Λ \ S) d where
  toFun p :=
    (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩,
     fun z => p ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
  invFun pq := fun x =>
    if hx : x.1 ∈ S then pq.1 ⟨x.1, Finset.mem_inter.mpr ⟨hx, x.2⟩⟩
    else pq.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  left_inv p := by
    funext x
    dsimp only
    split_ifs <;> rfl
  right_inv pq := by
    rcases pq with ⟨p_in, p_out⟩
    ext y
    · dsimp only
      have hyS : y.1 ∈ S := (Finset.mem_inter.mp y.2).1
      simp [hyS]
    · dsimp only
      have hzS : y.1 ∉ S := (Finset.mem_sdiff.mp y.2).2
      simp [hzS]

/-- `condExp S` is a contraction in operator norm: `opNorm (condExp S X) ≤ opNorm X`. -/
theorem opNorm_condExp_le {D d : ℕ} {Λ : Finset (Site D)} (hd : 0 < d) (S : Finset (Site D))
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    opNorm (condExp S X) ≤ opNorm X := by
  rw [opNorm_le_iff_sum_sq _ (show 0 ≤ opNorm X from norm_nonneg X)]
  intro v
  let e := equivSplitCfg (D := D) (d := d) (Λ := Λ) S
  let N : ℕ := d ^ (Λ \ S).card
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (pow_pos hd _)
  have hN_card : Fintype.card (Config (Λ \ S) d) = N := by
    simp [N, Fintype.card_pi, Fintype.card_fin]
  let vSlice : Config (Λ \ S) d → Config (Λ \ S) d → Config Λ d → ℂ :=
    fun p_out η q =>
      if (e q).2 = η then v (e.symm ((e q).1, p_out)) else 0
  have hSlice_norm : ∀ p_out η,
      ∑ q : Config Λ d, ‖vSlice p_out η q‖ ^ 2 =
        ∑ q_in : Config (S ∩ Λ) d, ‖v (e.symm (q_in, p_out))‖ ^ 2 := by
    intro p_out η
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q_in _ => ?_
    rw [Finset.sum_eq_single η]
    · dsimp only [vSlice]; rw [e.apply_symm_apply]; simp
    · intro ζ _ hζε
      dsimp only [vSlice]; rw [e.apply_symm_apply]; simp [hζε]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hentry : ∀ (p_in : Config (S ∩ Λ) d) (p_out : Config (Λ \ S) d),
      ((condExp S X) *ᵥ v) (e.symm (p_in, p_out)) =
        (((N : ℂ)⁻¹)) * ∑ η : Config (Λ \ S) d, (X *ᵥ vSlice p_out η) (e.symm (p_in, η)) := by
    intro p_in p_out
    simp only [Matrix.mulVec, dotProduct, condExp]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single p_out]
    · have hout_eq : ∀ q_in : Config (S ∩ Λ) d,
          ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S →
            e.symm (p_in, p_out) x = e.symm (q_in, p_out) x := by
        intro q_in x hxS
        simp [e, equivSplitCfg, hxS]
      have h1 : ∑ q_in : Config (S ∩ Λ) d,
          (if ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S →
              e.symm (p_in, p_out) x = e.symm (q_in, p_out) x then
            (((N : ℂ)⁻¹)) * ∑ η : Config (Λ \ S) d,
              X (spliceCfg S (e.symm (p_in, p_out)) η)
                (spliceCfg S (e.symm (q_in, p_out)) η)
          else 0) * v (e.symm (q_in, p_out)) =
          (((N : ℂ)⁻¹)) * ∑ η : Config (Λ \ S) d, ∑ q_in : Config (S ∩ Λ) d,
            X (e.symm (p_in, η)) (e.symm (q_in, η)) * v (e.symm (q_in, p_out)) := by
        trans ∑ q_in : Config (S ∩ Λ) d,
            (((N : ℂ)⁻¹)) * ∑ η : Config (Λ \ S) d,
              X (e.symm (p_in, η)) (e.symm (q_in, η)) * v (e.symm (q_in, p_out))
        · refine Finset.sum_congr rfl fun q_in _ => ?_
          rw [ite_true (hout_eq q_in), mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun η _ => ?_
          have hsp1 : spliceCfg S (e.symm (p_in, p_out)) η = e.symm (p_in, η) := by
            funext x; unfold spliceCfg
            by_cases hx : x.1 ∈ S <;> simp [e, equivSplitCfg, hx]
          have hsp2 : spliceCfg S (e.symm (q_in, p_out)) η = e.symm (q_in, η) := by
            funext x; unfold spliceCfg
            by_cases hx : x.1 ∈ S <;> simp [e, equivSplitCfg, hx]
          rw [hsp1, hsp2]
        · rw [← Finset.mul_sum, Finset.sum_comm]
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q_in _ => ?_
      rw [Finset.sum_eq_single η]
      · dsimp only [vSlice]; rw [e.apply_symm_apply]; simp
      · intro ζ _ hζε; dsimp only [vSlice]; rw [e.apply_symm_apply]; simp [hζε]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q_out _ hqne
      apply Finset.sum_eq_zero; intro q_in _
      have hnot : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S →
          e.symm (p_in, p_out) x = e.symm (q_in, q_out) x := by
        intro hall
        apply hqne; symm; funext z
        have hzΛ : z.1 ∈ Λ := (Finset.mem_sdiff.mp z.2).1
        have hzS : z.1 ∉ S := (Finset.mem_sdiff.mp z.2).2
        have := hall ⟨z.1, hzΛ⟩ hzS
        simpa [e, equivSplitCfg, hzS] using this
      rw [ite_false hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun p_out _ => ?_
  have hpoint : ∀ p_in : Config (S ∩ Λ) d,
      ‖((condExp S X) *ᵥ v) (e.symm (p_in, p_out))‖ ^ 2 ≤
        ((N : ℝ)⁻¹) * ∑ η : Config (Λ \ S) d,
          ‖(X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖ ^ 2 := by
    intro p_in
    rw [hentry p_in p_out, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Config (Λ \ S) d))
      (fun _ => (1 : ℝ)) (fun η => ‖(X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, hN_card, nsmul_eq_mul,
      mul_one] at hCS
    have hns : ‖∑ η : Config (Λ \ S) d, (X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖ ^ 2 ≤
        (N : ℝ) * ∑ η : Config (Λ \ S) d, ‖(X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hCS
    calc ((N : ℝ) ^ 2)⁻¹ * ‖∑ η : Config (Λ \ S) d, (X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖ ^ 2
        ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ η : Config (Λ \ S) d,
            ‖(X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hns (by positivity)
      _ = (N : ℝ)⁻¹ * ∑ η : Config (Λ \ S) d,
            ‖(X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖ ^ 2 := by
          have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
          field_simp
  calc ∑ p_in : Config (S ∩ Λ) d, ‖((condExp S X) *ᵥ v) (e.symm (p_in, p_out))‖ ^ 2
      ≤ ∑ p_in : Config (S ∩ Λ) d, ((N : ℝ)⁻¹) * ∑ η : Config (Λ \ S) d,
          ‖(X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖ ^ 2 :=
        Finset.sum_le_sum fun p_in _ => hpoint p_in
    _ = ((N : ℝ)⁻¹) * ∑ η : Config (Λ \ S) d, ∑ p_in : Config (S ∩ Λ) d,
          ‖(X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((N : ℝ)⁻¹) * ∑ η : Config (Λ \ S) d,
          (opNorm X) ^ 2 * ∑ q_in : Config (S ∩ Λ) d, ‖v (e.symm (q_in, p_out))‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η _ => ?_) (by positivity)
        have hdrop : ∑ p_in : Config (S ∩ Λ) d, ‖(X *ᵥ vSlice p_out η) (e.symm (p_in, η))‖ ^ 2 ≤
            ∑ p : Config Λ d, ‖(X *ᵥ vSlice p_out η) p‖ ^ 2 := by
          rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun p_in _ => ?_
          exact Finset.single_le_sum (f := fun ζ => ‖(X *ᵥ vSlice p_out η) (e.symm (p_in, ζ))‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ η)
        have hXbd := (opNorm_le_iff_sum_sq X (norm_nonneg X)).mp le_rfl (vSlice p_out η)
        rw [hSlice_norm p_out η] at hXbd
        exact hdrop.trans hXbd
    _ = (opNorm X) ^ 2 * ∑ q_in : Config (S ∩ Λ) d, ‖v (e.symm (q_in, p_out))‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, hN_card, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN_pos.ne', one_mul]

/-- `condExp S` as a continuous `ℂ`-linear map on `Matrix (Config Λ d) (Config Λ d) ℂ`. -/
noncomputable def condExpCLM {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D)) :
    Matrix (Config Λ d) (Config Λ d) ℂ →L[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := condExp S
      map_add' := condExp_add S
      map_smul' := condExp_smul S }

/-- Radius cutoff `R_Λ(x) = sup_{y ∈ Λ} dist(y, x)` covering the entire finite lattice `Λ`. -/
def latticeMaxRad {D : ℕ} (Λ : Finset (Site D)) (x : Site D) : ℕ :=
  Λ.sup (fun y => siteDist y x)

lemma ball_latticeMaxRad_eq {D : ℕ} (Λ : Finset (Site D)) (x : Site D) :
    Λ.filter (fun y => siteDist y x ≤ latticeMaxRad Λ x) = Λ := by
  rw [Finset.filter_eq_self]
  intro y hy
  exact Finset.le_sup (f := fun z => siteDist z x) hy

/-- Canonical telescoping shell of `X` around `x` at radius `r : Fin (latticeMaxRad Λ x + 1)`. -/
noncomputable def canonShell {D d : ℕ} {Λ : Finset (Site D)} (x : Site D)
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) (r : Fin (latticeMaxRad Λ x + 1)) :
    Matrix (Config Λ d) (Config Λ d) ℂ :=
  if r.val = 0 then
    condExp (Λ.filter fun y => siteDist y x ≤ 0) X
  else
    condExp (Λ.filter fun y => siteDist y x ≤ r.val) X -
      condExp (Λ.filter fun y => siteDist y x ≤ r.val - 1) X

/-- `canonShell x · r` as a continuous `ℂ`-linear map. -/
noncomputable def canonShellCLM {D d : ℕ} {Λ : Finset (Site D)} (x : Site D)
    (r : Fin (latticeMaxRad Λ x + 1)) :
    Matrix (Config Λ d) (Config Λ d) ℂ →L[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
  if r.val = 0 then
    condExpCLM (Λ.filter fun y => siteDist y x ≤ 0)
  else
    condExpCLM (Λ.filter fun y => siteDist y x ≤ r.val) -
      condExpCLM (Λ.filter fun y => siteDist y x ≤ r.val - 1)

lemma canonShellCLM_apply {D d : ℕ} {Λ : Finset (Site D)} (x : Site D)
    (r : Fin (latticeMaxRad Λ x + 1)) (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    canonShellCLM x r X = canonShell x X r := by
  unfold canonShellCLM canonShell
  split_ifs <;> rfl

lemma sum_canonShell_eq {D d : ℕ} {Λ : Finset (Site D)} (hd : 0 < d) (x : Site D)
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) :
    ∑ r : Fin (latticeMaxRad Λ x + 1), canonShell x X r = X := by
  have htele : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1),
        (if k = 0 then condExp (Λ.filter fun y => siteDist y x ≤ 0) X
         else condExp (Λ.filter fun y => siteDist y x ≤ k) X -
           condExp (Λ.filter fun y => siteDist y x ≤ k - 1) X) =
      condExp (Λ.filter fun y => siteDist y x ≤ n) X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp
  unfold canonShell
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    if k = 0 then condExp (Λ.filter fun y => siteDist y x ≤ 0) X
    else condExp (Λ.filter fun y => siteDist y x ≤ k) X -
      condExp (Λ.filter fun y => siteDist y x ≤ k - 1) X) (latticeMaxRad Λ x + 1)]
  rw [htele (latticeMaxRad Λ x), ball_latticeMaxRad_eq, condExp_univ_eq_self hd]

lemma supportedOn_canonShell {D d : ℕ} {Λ : Finset (Site D)} (x : Site D)
    (X : Matrix (Config Λ d) (Config Λ d) ℂ) (r : Fin (latticeMaxRad Λ x + 1)) :
    SupportedOn (Λ.filter fun y => siteDist y x ≤ r.val) (canonShell x X r) := by
  unfold canonShell
  split_ifs with hr0
  · rw [hr0]; exact supportedOn_condExp _ X
  · refine (supportedOn_condExp _ X).sub ?_
    refine SupportedOn.mono ?_ (supportedOn_condExp _ X)
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyΛ, hyd⟩
    exact Finset.mem_filter.mpr ⟨hyΛ, hyd.trans (Nat.sub_le _ _)⟩

lemma opNorm_canonShell_le_of_hasShellWeights {D d : ℕ} {Λ : Finset (Site D)} (hd : 0 < d)
    (x : Site D) {w C lam : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C) (hlam : 0 < lam)
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasShellWeights (fun _ : Unit => x) (fun _ => w) C lam X)
    (r : Fin (latticeMaxRad Λ x + 1)) :
    opNorm (canonShell x X r) ≤
      (2 / (1 - Real.exp (-lam))) * C * w * Real.exp (-(lam * (r.val : ℝ))) := by
  rcases hX with ⟨R, sh, rfl, hsupp, hbd⟩
  simp only [Fintype.sum_unique] at *
  have hq1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - Real.exp (-lam) := sub_pos.mpr hq1
  unfold canonShell
  split_ifs with hr0
  · rw [hr0, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    calc opNorm (condExp (Λ.filter fun y => siteDist y x ≤ 0) (∑ k : Fin (R + 1), sh () k))
        ≤ opNorm (∑ k : Fin (R + 1), sh () k) := opNorm_condExp_le hd _ _
      _ ≤ ∑ k : Fin (R + 1), opNorm (sh () k) := norm_sum_le _ _
      _ ≤ ∑ k : Fin (R + 1), C * w * Real.exp (-(lam * (k.val : ℝ))) :=
          Finset.sum_le_sum fun k _ => hbd () k
      _ = C * w * ∑ k : Fin (R + 1), Real.exp (-(lam * (k.val : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ C * w * (1 / (1 - Real.exp (-lam))) :=
          mul_le_mul_of_nonneg_left (sum_fin_exp_neg_le hlam R) (mul_nonneg hC hw)
      _ ≤ (2 / (1 - Real.exp (-lam))) * C * w := by
          have h12 : 1 / (1 - Real.exp (-lam)) ≤ 2 / (1 - Real.exp (-lam)) :=
            div_le_div_of_nonneg_right (by norm_num) h1q.le
          calc C * w * (1 / (1 - Real.exp (-lam)))
              ≤ C * w * (2 / (1 - Real.exp (-lam))) :=
                mul_le_mul_of_nonneg_left h12 (mul_nonneg hC hw)
            _ = (2 / (1 - Real.exp (-lam))) * C * w := by ring
  · let B_prev := Λ.filter (fun y => siteDist y x ≤ r.val - 1)
    let B_cur := Λ.filter (fun y => siteDist y x ≤ r.val)
    have hprev_sub : B_prev ⊆ B_cur := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyΛ, hyd⟩
      exact Finset.mem_filter.mpr ⟨hyΛ, hyd.trans (Nat.sub_le _ _)⟩
    have hcomp : ∀ M : Matrix (Config Λ d) (Config Λ d) ℂ,
        condExp B_cur M - condExp B_prev M = condExp B_cur (M - condExp B_prev M) := by
      intro M
      rw [condExp_sub, condExp_eq_self_of_supportedOn hd
        (SupportedOn.mono hprev_sub (supportedOn_condExp B_prev M))]
    rw [hcomp, condExp_sum]
    have htail : (∑ k : Fin (R + 1), sh () k) - (∑ k : Fin (R + 1), condExp B_prev (sh () k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
          (sh () k - condExp B_prev (sh () k)) := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (R + 1) => r.val ≤ k.val)]
      have hvan : ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => ¬ r.val ≤ k.val),
          (sh () k - condExp B_prev (sh () k)) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hkr : k.val ≤ r.val - 1 := by
          have := (Finset.mem_filter.mp hk).2
          omega
        have hsubk : (Λ.filter fun y => siteDist y x ≤ k.val) ⊆ B_prev := by
          intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyΛ, hyd⟩
          exact Finset.mem_filter.mpr ⟨hyΛ, hyd.trans hkr⟩
        rw [condExp_eq_self_of_supportedOn hd (SupportedOn.mono hsubk (hsupp () k)), sub_self]
      rw [hvan, add_zero]
    rw [htail]
    calc opNorm (condExp B_cur
            (∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
              (sh () k - condExp B_prev (sh () k))))
        ≤ opNorm (∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
            (sh () k - condExp B_prev (sh () k))) := opNorm_condExp_le hd _ _
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
            opNorm (sh () k - condExp B_prev (sh () k)) := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
            2 * C * w * Real.exp (-(lam * (k.val : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : opNorm (sh () k - condExp B_prev (sh () k)) ≤ 2 * opNorm (sh () k) := by
            calc opNorm (sh () k - condExp B_prev (sh () k))
                ≤ opNorm (sh () k) + opNorm (condExp B_prev (sh () k)) := norm_sub_le _ _
              _ ≤ opNorm (sh () k) + opNorm (sh () k) :=
                  add_le_add le_rfl (opNorm_condExp_le hd _ _)
              _ = 2 * opNorm (sh () k) := by ring
          calc opNorm (sh () k - condExp B_prev (sh () k))
              ≤ 2 * (C * w * Real.exp (-(lam * (k.val : ℝ)))) :=
                h1.trans (mul_le_mul_of_nonneg_left (hbd () k) (by norm_num))
            _ = 2 * C * w * Real.exp (-(lam * (k.val : ℝ))) := by ring
      _ ≤ (2 / (1 - Real.exp (-lam))) * C * w * Real.exp (-(lam * (r.val : ℝ))) := by
          let shift : Fin (R + 1) → ℕ := fun k => k.val - r.val
          have hinj : Set.InjOn shift
              (Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val)) := by
            intro k₁ hk₁ k₂ hk₂ heq
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            exact Fin.ext (by dsimp only [shift] at heq; omega)
          have himg : (Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val)).image shift ⊆
              Finset.range (R + 1) := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
            exact Finset.mem_range.mpr (by dsimp only [shift]; omega)
          have hrew : ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
              2 * C * w * Real.exp (-(lam * (k.val : ℝ))) =
              (2 * C * w * Real.exp (-(lam * (r.val : ℝ)))) *
                ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
                  Real.exp (-(lam * ((shift k : ℕ) : ℝ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkr : r.val + shift k = k.val := by
              have := (Finset.mem_filter.mp hk).2; dsimp only [shift]; omega
            rw [← hkr, Nat.cast_add]
            have : Real.exp (-(lam * ((r.val : ℝ) + ((shift k : ℕ) : ℝ)))) =
                Real.exp (-(lam * (r.val : ℝ))) * Real.exp (-(lam * ((shift k : ℕ) : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [this]; ring
          rw [hrew]
          have hsum_le : ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
              Real.exp (-(lam * ((shift k : ℕ) : ℝ))) ≤ 1 / (1 - Real.exp (-lam)) := by
            calc ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
                  Real.exp (-(lam * ((shift k : ℕ) : ℝ)))
                = ∑ m ∈ (Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val)).image shift,
                    Real.exp (-(lam * (m : ℝ))) :=
                  (Finset.sum_image (f := fun m : ℕ => Real.exp (-(lam * (m : ℝ)))) hinj).symm
              _ ≤ ∑ m ∈ Finset.range (R + 1), Real.exp (-(lam * (m : ℝ))) :=
                  Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Real.exp_nonneg _)
              _ ≤ 1 / (1 - Real.exp (-lam)) := sum_range_exp_neg_le hlam (R + 1)
          calc (2 * C * w * Real.exp (-(lam * (r.val : ℝ)))) *
                ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) => r.val ≤ k.val),
                  Real.exp (-(lam * ((shift k : ℕ) : ℝ)))
              ≤ (2 * C * w * Real.exp (-(lam * (r.val : ℝ)))) * (1 / (1 - Real.exp (-lam))) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = (2 / (1 - Real.exp (-lam))) * C * w * Real.exp (-(lam * (r.val : ℝ))) := by ring

/-- Master Bochner-integral single-center shell-weight lifting via `canonShell`. -/
theorem hasShellWeights_integral_ball {D d : ℕ} {Λ : Finset (Site D)} (hd : 0 < d)
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (x : Site D) {w lam : ℝ} (hw : 0 ≤ w) (hlam : 0 < lam)
    (Y : α → Matrix (Config Λ d) (Config Λ d) ℂ) (K : α → ℝ)
    (hY_int : Integrable Y μ) (hK_int : Integrable K μ)
    (hK_nn : ∀ᵐ a ∂μ, 0 ≤ K a)
    (hY_sh : ∀ᵐ a ∂μ, HasShellWeights (fun _ : Unit => x) (fun _ => w) (K a) lam (Y a)) :
    HasShellWeights (fun _ : Unit => x) (fun _ => w)
      ((2 / (1 - Real.exp (-lam))) * ∫ a, K a ∂μ) lam (∫ a, Y a ∂μ) := by
  refine ⟨latticeMaxRad Λ x, fun _ r => canonShell x (∫ a, Y a ∂μ) r, ?_, ?_, ?_⟩
  · simp only [Fintype.sum_unique]
    exact (sum_canonShell_eq hd x _).symm
  · intro _ r
    exact supportedOn_canonShell x _ r
  · intro _ r
    dsimp only
    have hcomm : canonShell x (∫ a, Y a ∂μ) r = ∫ a, canonShell x (Y a) r ∂μ := by
      simp_rw [← canonShellCLM_apply]
      exact ((canonShellCLM x r).integral_comp_comm hY_int).symm
    rw [hcomm]
    unfold opNorm
    calc ‖∫ a, canonShell x (Y a) r ∂μ‖
        ≤ ∫ a, ‖canonShell x (Y a) r‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ a, (2 / (1 - Real.exp (-lam))) * K a * w * Real.exp (-(lam * (r.val : ℝ))) ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
            (by
              filter_upwards [hK_nn, hY_sh] with a ha_nn ha_sh
              exact opNorm_canonShell_le_of_hasShellWeights hd x hw ha_nn hlam ha_sh r)
          have h1 : (fun a => (2 / (1 - Real.exp (-lam))) * K a * w * Real.exp (-(lam * (r.val : ℝ)))) =
              fun a => ((2 / (1 - Real.exp (-lam))) * w * Real.exp (-(lam * (r.val : ℝ)))) * K a := by
            funext a; ring
          rw [h1]
          exact hK_int.const_mul _
      _ = ((2 / (1 - Real.exp (-lam))) * ∫ a, K a ∂μ) * w * Real.exp (-(lam * (r.val : ℝ))) := by
          have h1 : (fun a => (2 / (1 - Real.exp (-lam))) * K a * w * Real.exp (-(lam * (r.val : ℝ)))) =
              fun a => ((2 / (1 - Real.exp (-lam))) * w * Real.exp (-(lam * (r.val : ℝ)))) * K a := by
            funext a; ring
          rw [h1, integral_const_mul]
          ring

/-! ### `HasShellWeights` and `HasAllShellWeights` combinators, `lr_comm_of_localHamiltonian`, and `lr_realtime_allShells` -/

lemma HasShellWeights.zero_mat {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    (centers : J → Site D) (weights : J → ℝ) (hw : ∀ j, 0 ≤ weights j)
    {C lam : ℝ} (hC : 0 ≤ C) :
    HasShellWeights centers weights C lam (0 : Matrix (Config Λ d) (Config Λ d) ℂ) := by
  refine ⟨0, fun _ _ => 0, by simp, fun _ _ => SupportedOn.zero _, fun j r => ?_⟩
  change ‖(0 : Matrix (Config Λ d) (Config Λ d) ℂ)‖ ≤ _
  rw [norm_zero]
  exact mul_nonneg (mul_nonneg hC (hw j)) (Real.exp_nonneg _)

lemma HasShellWeights.mono_const {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    {centers : J → Site D} {weights : J → ℝ} (hw : ∀ j, 0 ≤ weights j)
    {C₁ C₂ lam : ℝ} (hC : C₁ ≤ C₂)
    {X : Matrix (Config Λ d) (Config Λ d) ℂ} (hX : HasShellWeights centers weights C₁ lam X) :
    HasShellWeights centers weights C₂ lam X := by
  rcases hX with ⟨R, sh, rfl, hsupp, hbd⟩
  refine ⟨R, sh, rfl, hsupp, fun j r => (hbd j r).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (hw j)) (Real.exp_nonneg _)

lemma HasShellWeights.smul {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    {centers : J → Site D} {weights : J → ℝ} (_hw : ∀ j, 0 ≤ weights j)
    {C K lam : ℝ} (_hC : 0 ≤ C) (c : ℂ) (hc : ‖c‖ ≤ K)
    {X : Matrix (Config Λ d) (Config Λ d) ℂ} (hX : HasShellWeights centers weights C lam X) :
    HasShellWeights centers weights (K * C) lam (c • X) := by
  rcases hX with ⟨R, sh, rfl, hsupp, hbd⟩
  refine ⟨R, fun j r => c • sh j r, ?_, fun j r => (hsupp j r).smul c, fun j r => ?_⟩
  · simp [Finset.smul_sum]
  · unfold opNorm
    calc ‖c • sh j r‖ = ‖c‖ * ‖sh j r‖ := norm_smul _ _
      _ ≤ K * (C * weights j * Real.exp (-(lam * (r.val : ℝ)))) := by
          have h1 : ‖c‖ * ‖sh j r‖ ≤ K * ‖sh j r‖ :=
            mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          have hK : 0 ≤ K := (norm_nonneg c).trans hc
          exact h1.trans (mul_le_mul_of_nonneg_left (hbd j r) hK)
      _ = (K * C) * weights j * Real.exp (-(lam * (r.val : ℝ))) := by ring

lemma HasShellWeights.add {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    {centers : J → Site D} {weights : J → ℝ} (hw : ∀ j, 0 ≤ weights j)
    {C₁ C₂ lam : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {X₁ X₂ : Matrix (Config Λ d) (Config Λ d) ℂ}
    (h₁ : HasShellWeights centers weights C₁ lam X₁)
    (h₂ : HasShellWeights centers weights C₂ lam X₂) :
    HasShellWeights centers weights (C₁ + C₂) lam (X₁ + X₂) := by
  rcases h₁ with ⟨R₁, sh₁, rfl, hsupp₁, hbd₁⟩
  rcases h₂ with ⟨R₂, sh₂, rfl, hsupp₂, hbd₂⟩
  let R := max R₁ R₂
  let pad₁ : J → Fin (R + 1) → Matrix (Config Λ d) (Config Λ d) ℂ := fun j r =>
    if hr : r.val < R₁ + 1 then sh₁ j ⟨r.val, hr⟩ else 0
  let pad₂ : J → Fin (R + 1) → Matrix (Config Λ d) (Config Λ d) ℂ := fun j r =>
    if hr : r.val < R₂ + 1 then sh₂ j ⟨r.val, hr⟩ else 0
  have hsum₁ : ∀ j, ∑ r : Fin (R + 1), pad₁ j r = ∑ r : Fin (R₁ + 1), sh₁ j r := by
    intro j
    have hrhs : ∑ r : Fin (R₁ + 1), sh₁ j r =
        ∑ r : Fin (R₁ + 1), (if hn : r.val < R₁ + 1 then sh₁ j ⟨r.val, hn⟩ else 0) :=
      Finset.sum_congr rfl fun r _ => by simp [r.isLt]
    rw [hrhs]
    dsimp only [pad₁]
    rw [Fin.sum_univ_eq_sum_range (fun n => if hn : n < R₁ + 1 then sh₁ j ⟨n, hn⟩ else 0) (R + 1),
      Fin.sum_univ_eq_sum_range (fun n => if hn : n < R₁ + 1 then sh₁ j ⟨n, hn⟩ else 0) (R₁ + 1)]
    refine (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_left R₁ R₂) 1)) ?_).symm
    intro n _ hn
    have hnot : ¬ n < R₁ + 1 := fun hlt => hn (Finset.mem_range.mpr hlt)
    simp [hnot]
  have hsum₂ : ∀ j, ∑ r : Fin (R + 1), pad₂ j r = ∑ r : Fin (R₂ + 1), sh₂ j r := by
    intro j
    have hrhs : ∑ r : Fin (R₂ + 1), sh₂ j r =
        ∑ r : Fin (R₂ + 1), (if hn : r.val < R₂ + 1 then sh₂ j ⟨r.val, hn⟩ else 0) :=
      Finset.sum_congr rfl fun r _ => by simp [r.isLt]
    rw [hrhs]
    dsimp only [pad₂]
    rw [Fin.sum_univ_eq_sum_range (fun n => if hn : n < R₂ + 1 then sh₂ j ⟨n, hn⟩ else 0) (R + 1),
      Fin.sum_univ_eq_sum_range (fun n => if hn : n < R₂ + 1 then sh₂ j ⟨n, hn⟩ else 0) (R₂ + 1)]
    refine (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_right R₁ R₂) 1)) ?_).symm
    intro n _ hn
    have hnot : ¬ n < R₂ + 1 := fun hlt => hn (Finset.mem_range.mpr hlt)
    simp [hnot]
  refine ⟨R, fun j r => pad₁ j r + pad₂ j r, ?_, ?_, ?_⟩
  · simp_rw [Finset.sum_add_distrib, hsum₁, hsum₂]
  · intro j r
    refine (?_ : SupportedOn _ (pad₁ j r)).add (?_ : SupportedOn _ (pad₂ j r))
    · dsimp only [pad₁]; split_ifs with hr
      · exact hsupp₁ j ⟨r.val, hr⟩
      · exact SupportedOn.zero _
    · dsimp only [pad₂]; split_ifs with hr
      · exact hsupp₂ j ⟨r.val, hr⟩
      · exact SupportedOn.zero _
  · intro j r
    have hb₁ : opNorm (pad₁ j r) ≤ C₁ * weights j * Real.exp (-(lam * (r.val : ℝ))) := by
      dsimp only [pad₁]; split_ifs with hr
      · exact hbd₁ j ⟨r.val, hr⟩
      · change ‖(0 : Matrix _ _ ℂ)‖ ≤ _; rw [norm_zero]; have := hw j; positivity
    have hb₂ : opNorm (pad₂ j r) ≤ C₂ * weights j * Real.exp (-(lam * (r.val : ℝ))) := by
      dsimp only [pad₂]; split_ifs with hr
      · exact hbd₂ j ⟨r.val, hr⟩
      · change ‖(0 : Matrix _ _ ℂ)‖ ≤ _; rw [norm_zero]; have := hw j; positivity
    calc opNorm (pad₁ j r + pad₂ j r) ≤ opNorm (pad₁ j r) + opNorm (pad₂ j r) := norm_add_le _ _
      _ ≤ C₁ * weights j * Real.exp (-(lam * (r.val : ℝ))) +
            C₂ * weights j * Real.exp (-(lam * (r.val : ℝ))) := add_le_add hb₁ hb₂
      _ = (C₁ + C₂) * weights j * Real.exp (-(lam * (r.val : ℝ))) := by ring

lemma HasShellWeights.sub {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    {centers : J → Site D} {weights : J → ℝ} (hw : ∀ j, 0 ≤ weights j)
    {C₁ C₂ lam : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {X₁ X₂ : Matrix (Config Λ d) (Config Λ d) ℂ}
    (h₁ : HasShellWeights centers weights C₁ lam X₁)
    (h₂ : HasShellWeights centers weights C₂ lam X₂) :
    HasShellWeights centers weights (C₁ + C₂) lam (X₁ - X₂) := by
  rw [sub_eq_add_neg, show -X₂ = (-1 : ℂ) • X₂ by simp]
  have h2' := h₂.smul hw hC₂ (-1 : ℂ) (by norm_num : ‖(-1 : ℂ)‖ ≤ 1)
  rw [one_mul] at h2'
  exact h₁.add hw hC₁ hC₂ h2'

lemma HasShellWeights.conjTranspose {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    {centers : J → Site D} {weights : J → ℝ} {C lam : ℝ}
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasShellWeights centers weights C lam X) :
    HasShellWeights centers weights C lam Xᴴ := by
  rcases hX with ⟨R, sh, rfl, hsupp, hbd⟩
  refine ⟨R, fun j r => (sh j r)ᴴ, ?_, fun j r => (hsupp j r).conjTranspose, fun j r => ?_⟩
  · simp only [conjTranspose_sum]
  · unfold opNorm; rw [Matrix.l2_opNorm_conjTranspose]; exact hbd j r

lemma HasShellWeights.hermPart {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    {centers : J → Site D} {weights : J → ℝ} (hw : ∀ j, 0 ≤ weights j) {C lam : ℝ} (hC : 0 ≤ C)
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasShellWeights centers weights C lam X) :
    HasShellWeights centers weights C lam (hermPart X) := by
  unfold _root_.ThermalTriviality.hermPart
  have hsum := hX.add hw hC hC hX.conjTranspose
  have hsm := hsum.smul hw (by positivity) (1 / 2 : ℂ) (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2)
  have heq : (1 / 2 : ℝ) * (C + C) = C := by ring
  rwa [heq] at hsm

lemma HasShellWeights.opNorm_le_sum_weights {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    {centers : J → Site D} {weights : J → ℝ} (hw : ∀ j, 0 ≤ weights j)
    {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasShellWeights centers weights C lam X) :
    opNorm X ≤ (C / (1 - Real.exp (-lam))) * ∑ j : J, weights j := by
  rcases hX with ⟨R, sh, rfl, _, hbd⟩
  calc opNorm (∑ j : J, ∑ r : Fin (R + 1), sh j r)
      ≤ ∑ j : J, ∑ r : Fin (R + 1), opNorm (sh j r) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j : J, ∑ r : Fin (R + 1), C * weights j * Real.exp (-(lam * (r.val : ℝ))) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hbd j r
    _ = C * (∑ j : J, weights j) * ∑ r : Fin (R + 1), Real.exp (-(lam * (r.val : ℝ))) := by
        calc ∑ j : J, ∑ r : Fin (R + 1), C * weights j * Real.exp (-(lam * (r.val : ℝ)))
            = ∑ j : J, (C * weights j) * ∑ r : Fin (R + 1), Real.exp (-(lam * (r.val : ℝ))) :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ j : J, C * weights j) * ∑ r : Fin (R + 1), Real.exp (-(lam * (r.val : ℝ))) :=
              (Finset.sum_mul _ _ _).symm
          _ = C * (∑ j : J, weights j) * ∑ r : Fin (R + 1), Real.exp (-(lam * (r.val : ℝ))) := by
              rw [← Finset.mul_sum]
    _ ≤ C * (∑ j : J, weights j) * (1 / (1 - Real.exp (-lam))) := by
        refine mul_le_mul_of_nonneg_left (sum_fin_exp_neg_le hlam R) ?_
        exact mul_nonneg hC (Finset.sum_nonneg fun j _ => hw j)
    _ = (C / (1 - Real.exp (-lam))) * ∑ j : J, weights j := by ring

/-- Product of two shell-weighted operators centered at the SAME site `x`. -/
lemma HasAllShellWeights.mul_single_center {D d : ℕ} {Λ : Finset (Site D)}
    (x : Site D) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {p₁ p₂ : ℝ → ℝ} (hp₁ : ∀ μ, 0 < μ → 0 ≤ p₁ μ) (hp₂ : ∀ μ, 0 < μ → 0 ≤ p₂ μ)
    {X₁ X₂ : Matrix (Config Λ d) (Config Λ d) ℂ}
    (h₁ : HasAllShellWeights (fun _ : Unit => x) (fun _ => w₁) p₁ X₁)
    (h₂ : HasAllShellWeights (fun _ : Unit => x) (fun _ => w₂) p₂ X₂) :
    HasAllShellWeights (fun _ : Unit => x) (fun _ => w₁ * w₂)
      (fun lam => (p₁ (lam + 1) * p₂ (lam + 1)) / (1 - Real.exp (-1)) ^ 2) (X₁ * X₂) := by
  intro lam hlam
  have hlam1 : 0 < lam + 1 := by linarith
  rcases h₁ (lam + 1) hlam1 with ⟨R₁, sh₁, rfl, hsupp₁, hbd₁⟩
  rcases h₂ (lam + 1) hlam1 with ⟨R₂, sh₂, rfl, hsupp₂, hbd₂⟩
  simp only [Fintype.sum_unique] at *
  let R := R₁ + R₂
  let sh : Unit → Fin (R + 1) → Matrix (Config Λ d) (Config Λ d) ℂ := fun _ r =>
    ∑ p ∈ Finset.univ.filter (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) => p.1.val + p.2.val = r.val),
      sh₁ () p.1 * sh₂ () p.2
  refine ⟨R, sh, ?_, ?_, ?_⟩
  · simp only [Fintype.sum_unique, sh]
    trans ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1), sh₁ () r₁ * sh₂ () r₂
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
    · rw [← Fintype.sum_prod_type (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) => sh₁ () p.1 * sh₂ () p.2)]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin (R₁ + 1) × Fin (R₂ + 1))))
        (t := (Finset.univ : Finset (Fin (R + 1))))
        (f := fun p : Fin (R₁ + 1) × Fin (R₂ + 1) => sh₁ () p.1 * sh₂ () p.2)
        (g := fun p : Fin (R₁ + 1) × Fin (R₂ + 1) => (⟨p.1.val + p.2.val, by omega⟩ : Fin (R + 1)))
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp [Fin.ext_iff]
  · intro _ r
    refine SupportedOn.sum _ _ _ fun p hp => ?_
    have hpr : p.1.val + p.2.val = r.val := (Finset.mem_filter.mp hp).2
    have hsub₁ : (Λ.filter fun y => siteDist y x ≤ p.1.val) ⊆
        (Λ.filter fun y => siteDist y x ≤ r.val) := by
      intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyΛ, hd1⟩
      exact Finset.mem_filter.mpr ⟨hyΛ, by omega⟩
    have hsub₂ : (Λ.filter fun y => siteDist y x ≤ p.2.val) ⊆
        (Λ.filter fun y => siteDist y x ≤ r.val) := by
      intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyΛ, hd2⟩
      exact Finset.mem_filter.mpr ⟨hyΛ, by omega⟩
    exact (SupportedOn.mono hsub₁ (hsupp₁ () p.1)).mul_same (SupportedOn.mono hsub₂ (hsupp₂ () p.2))
  · intro _ r
    dsimp only [sh]
    calc opNorm (∑ p ∈ Finset.univ.filter
            (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) => p.1.val + p.2.val = r.val),
            sh₁ () p.1 * sh₂ () p.2)
        ≤ ∑ p ∈ Finset.univ.filter
            (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) => p.1.val + p.2.val = r.val),
            opNorm (sh₁ () p.1) * opNorm (sh₂ () p.2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_mul_le _ _)
      _ ≤ ∑ p ∈ Finset.univ.filter
            (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) => p.1.val + p.2.val = r.val),
            (p₁ (lam + 1) * p₂ (lam + 1)) * (w₁ * w₂) * Real.exp (-(lam * (r.val : ℝ))) *
              (Real.exp (-(p.1.val : ℝ)) * Real.exp (-(p.2.val : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr : (p.1.val : ℝ) + (p.2.val : ℝ) = (r.val : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hp).2
          have hmul := mul_le_mul (hbd₁ () p.1) (hbd₂ () p.2) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (hp₁ _ hlam1) hw₁) (Real.exp_nonneg _))
          refine hmul.trans (le_of_eq ?_)
          have hexp : Real.exp (-((lam + 1) * (p.1.val : ℝ))) *
              Real.exp (-((lam + 1) * (p.2.val : ℝ))) =
              Real.exp (-(lam * (r.val : ℝ))) *
                (Real.exp (-(p.1.val : ℝ)) * Real.exp (-(p.2.val : ℝ))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← hpr]; congr 1; ring
          calc (p₁ (lam + 1) * w₁ * Real.exp (-((lam + 1) * (p.1.val : ℝ)))) *
                (p₂ (lam + 1) * w₂ * Real.exp (-((lam + 1) * (p.2.val : ℝ))))
              = (p₁ (lam + 1) * p₂ (lam + 1)) * (w₁ * w₂) *
                  (Real.exp (-((lam + 1) * (p.1.val : ℝ))) *
                    Real.exp (-((lam + 1) * (p.2.val : ℝ)))) := by ring
            _ = _ := by rw [hexp]; ring
      _ ≤ ∑ p : Fin (R₁ + 1) × Fin (R₂ + 1),
            (p₁ (lam + 1) * p₂ (lam + 1)) * (w₁ * w₂) * Real.exp (-(lam * (r.val : ℝ))) *
              (Real.exp (-(p.1.val : ℝ)) * Real.exp (-(p.2.val : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ?_
          have := hp₁ _ hlam1; have := hp₂ _ hlam1; positivity
      _ ≤ ((p₁ (lam + 1) * p₂ (lam + 1)) / (1 - Real.exp (-1)) ^ 2) * (w₁ * w₂) *
            Real.exp (-(lam * (r.val : ℝ))) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
          have hprod : (∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
              Real.exp (-(r₁.val : ℝ)) * Real.exp (-(r₂.val : ℝ))) =
              (∑ r₁ : Fin (R₁ + 1), Real.exp (-(1 * (r₁.val : ℝ)))) *
                (∑ r₂ : Fin (R₂ + 1), Real.exp (-(1 * (r₂.val : ℝ)))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [← Finset.mul_sum]; simp [one_mul]
          rw [hprod]
          have hg1 := sum_fin_exp_neg_le zero_lt_one R₁
          have hg2 := sum_fin_exp_neg_le zero_lt_one R₂
          have hq1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          have h1q : 0 < 1 - Real.exp (-1) := sub_pos.mpr hq1
          have hg12 : (∑ r₁ : Fin (R₁ + 1), Real.exp (-(1 * (r₁.val : ℝ)))) *
              (∑ r₂ : Fin (R₂ + 1), Real.exp (-(1 * (r₂.val : ℝ)))) ≤
              1 / (1 - Real.exp (-1)) ^ 2 := by
            calc _ ≤ (1 / (1 - Real.exp (-1))) * (1 / (1 - Real.exp (-1))) :=
                  mul_le_mul hg1 hg2 (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity)
              _ = 1 / (1 - Real.exp (-1)) ^ 2 := by field_simp
          have := hp₁ _ hlam1; have := hp₂ _ hlam1
          calc (p₁ (lam + 1) * p₂ (lam + 1)) * (w₁ * w₂) * Real.exp (-(lam * (r.val : ℝ))) *
                ((∑ r₁ : Fin (R₁ + 1), Real.exp (-(1 * (r₁.val : ℝ)))) *
                  (∑ r₂ : Fin (R₂ + 1), Real.exp (-(1 * (r₂.val : ℝ)))))
              ≤ (p₁ (lam + 1) * p₂ (lam + 1)) * (w₁ * w₂) * Real.exp (-(lam * (r.val : ℝ))) *
                  (1 / (1 - Real.exp (-1)) ^ 2) :=
                mul_le_mul_of_nonneg_left hg12 (by positivity)
            _ = _ := by ring

/-- Master flattening lemma with configurable decay step `ε > 0`. -/
theorem flatten_linear_ball_to_shells_step {D d : ℕ} {Λ : Finset (Site D)}
    {J : Type*} [Fintype J]
    (Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ)
    (centers : J → Site D) (weights : J → ℝ) (hw : ∀ j, 0 ≤ weights j)
    {profile : ℝ → ℝ}
    {C_Φ lam δ ε : ℝ} (hCΦ : 0 ≤ C_Φ) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hprof : 0 ≤ profile (lam + δ + ε))
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasAllShellWeights centers weights profile X)
    (hΦ_ball : ∀ (x : Site D) (r₁ : ℕ) (O : Matrix (Config Λ d) (Config Λ d) ℂ),
      SupportedOn (Λ.filter fun y => siteDist y x ≤ r₁) O →
      HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O)
        (C_Φ * Real.exp ((lam + δ) * (r₁ : ℝ))) lam (Φ O)) :
    HasShellWeights centers weights
      (C_Φ * (1 / (1 - Real.exp (-ε))) * profile (lam + δ + ε)) lam (Φ X) := by
  classical
  have hrate : 0 < lam + δ + ε := by linarith
  rcases hX (lam + δ + ε) hrate with ⟨R₁, sh₁, rfl, hsupp₁, hbd₁⟩
  have hsub_sh : ∀ (j : J) (r₁ : Fin (R₁ + 1)),
      HasShellWeights (fun _ : Unit => centers j) (fun _ => opNorm (sh₁ j r₁))
        (C_Φ * Real.exp ((lam + δ) * (r₁.val : ℝ))) lam (Φ (sh₁ j r₁)) :=
    fun j r₁ => hΦ_ball (centers j) r₁.val (sh₁ j r₁) (hsupp₁ j r₁)
  let R₂ : J × Fin (R₁ + 1) → ℕ := fun p => Classical.choose (hsub_sh p.1 p.2)
  let sh₂ : ∀ p : J × Fin (R₁ + 1), Unit → Fin (R₂ p + 1) →
      Matrix (Config Λ d) (Config Λ d) ℂ :=
    fun p => Classical.choose (Classical.choose_spec (hsub_sh p.1 p.2))
  have hsh₂_spec : ∀ p : J × Fin (R₁ + 1),
      Φ (sh₁ p.1 p.2) = ∑ r₂ : Fin (R₂ p + 1), sh₂ p () r₂ ∧
      (∀ r₂, SupportedOn (Λ.filter fun y => siteDist y (centers p.1) ≤ r₂.val) (sh₂ p () r₂)) ∧
      (∀ r₂, opNorm (sh₂ p () r₂) ≤
        (C_Φ * Real.exp ((lam + δ) * (p.2.val : ℝ))) * opNorm (sh₁ p.1 p.2) *
          Real.exp (-(lam * (r₂.val : ℝ)))) := by
    intro p
    have hs := Classical.choose_spec (Classical.choose_spec (hsub_sh p.1 p.2))
    simp only [Fintype.sum_unique] at hs
    exact ⟨hs.1, fun r₂ => hs.2.1 () r₂, fun r₂ => hs.2.2 () r₂⟩
  let R_max : ℕ := Finset.univ.sup R₂
  let newSh : J → Fin (R_max + 1) → Matrix (Config Λ d) (Config Λ d) ℂ := fun j r₂ =>
    ∑ r₁ : Fin (R₁ + 1),
      if hr : r₂.val < R₂ (j, r₁) + 1 then sh₂ (j, r₁) () ⟨r₂.val, hr⟩ else 0
  refine ⟨R_max, newSh, ?_, ?_, ?_⟩
  · simp only [map_sum, newSh]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [(hsh₂_spec (j, r₁)).1]
    have hlhs : ∑ r₂ : Fin (R₂ (j, r₁) + 1), sh₂ (j, r₁) () r₂ =
        ∑ r₂ : Fin (R₂ (j, r₁) + 1),
          (if hn : r₂.val < R₂ (j, r₁) + 1 then sh₂ (j, r₁) () ⟨r₂.val, hn⟩ else 0) :=
      Finset.sum_congr rfl fun r₂ _ => by simp [r₂.isLt]
    rw [hlhs,
      Fin.sum_univ_eq_sum_range (fun n => if hn : n < R₂ (j, r₁) + 1 then sh₂ (j, r₁) () ⟨n, hn⟩ else 0) (R_max + 1),
      Fin.sum_univ_eq_sum_range (fun n => if hn : n < R₂ (j, r₁) + 1 then sh₂ (j, r₁) () ⟨n, hn⟩ else 0) (R₂ (j, r₁) + 1)]
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right
      (Finset.le_sup (f := R₂) (Finset.mem_univ (j, r₁))) 1)) ?_
    intro n _ hn
    have hnot : ¬ n < R₂ (j, r₁) + 1 := fun hlt => hn (Finset.mem_range.mpr hlt)
    simp [hnot]
  · intro j r₂
    refine SupportedOn.sum _ _ _ fun r₁ _ => ?_
    split_ifs with hr
    · exact (hsh₂_spec (j, r₁)).2.1 ⟨r₂.val, hr⟩
    · exact SupportedOn.zero _
  · intro j r₂
    dsimp only [newSh]
    calc opNorm (∑ r₁ : Fin (R₁ + 1),
            if hr : r₂.val < R₂ (j, r₁) + 1 then sh₂ (j, r₁) () ⟨r₂.val, hr⟩ else 0)
        ≤ ∑ r₁ : Fin (R₁ + 1),
            opNorm (if hr : r₂.val < R₂ (j, r₁) + 1 then sh₂ (j, r₁) () ⟨r₂.val, hr⟩ else 0) :=
          norm_sum_le _ _
      _ ≤ ∑ r₁ : Fin (R₁ + 1),
            C_Φ * profile (lam + δ + ε) * weights j * Real.exp (-(lam * (r₂.val : ℝ))) *
              Real.exp (-(ε * (r₁.val : ℝ))) := by
          refine Finset.sum_le_sum fun r₁ _ => ?_
          split_ifs with hr
          · have h2 := (hsh₂_spec (j, r₁)).2.2 ⟨r₂.val, hr⟩
            have h1 := hbd₁ j r₁
            have hcomb : (C_Φ * Real.exp ((lam + δ) * (r₁.val : ℝ))) * opNorm (sh₁ j r₁) *
                Real.exp (-(lam * (r₂.val : ℝ))) ≤
                (C_Φ * Real.exp ((lam + δ) * (r₁.val : ℝ))) *
                  (profile (lam + δ + ε) * weights j *
                    Real.exp (-((lam + δ + ε) * (r₁.val : ℝ)))) *
                  Real.exp (-(lam * (r₂.val : ℝ))) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ?_) (Real.exp_nonneg _)
              positivity
            refine (h2.trans hcomb).trans (le_of_eq ?_)
            have hexp : Real.exp ((lam + δ) * (r₁.val : ℝ)) *
                Real.exp (-((lam + δ + ε) * (r₁.val : ℝ))) = Real.exp (-(ε * (r₁.val : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
            calc (C_Φ * Real.exp ((lam + δ) * (r₁.val : ℝ))) *
                  (profile (lam + δ + ε) * weights j *
                    Real.exp (-((lam + δ + ε) * (r₁.val : ℝ)))) *
                  Real.exp (-(lam * (r₂.val : ℝ)))
                = C_Φ * profile (lam + δ + ε) * weights j * Real.exp (-(lam * (r₂.val : ℝ))) *
                    (Real.exp ((lam + δ) * (r₁.val : ℝ)) *
                      Real.exp (-((lam + δ + ε) * (r₁.val : ℝ)))) := by ring
              _ = _ := by rw [hexp]
          · change ‖(0 : Matrix _ _ ℂ)‖ ≤ _; rw [norm_zero]; have := hw j; positivity
      _ ≤ (C_Φ * (1 / (1 - Real.exp (-ε))) * profile (lam + δ + ε)) * weights j *
            Real.exp (-(lam * (r₂.val : ℝ))) := by
          rw [← Finset.mul_sum]
          have hg := sum_fin_exp_neg_le hε R₁
          have := hw j
          calc (C_Φ * profile (lam + δ + ε) * weights j * Real.exp (-(lam * (r₂.val : ℝ)))) *
                ∑ r₁ : Fin (R₁ + 1), Real.exp (-(ε * (r₁.val : ℝ)))
              ≤ (C_Φ * profile (lam + δ + ε) * weights j * Real.exp (-(lam * (r₂.val : ℝ)))) *
                  (1 / (1 - Real.exp (-ε))) :=
                mul_le_mul_of_nonneg_left hg (by positivity)
            _ = _ := by ring

/-- Master flattening lemma: any linear map `Φ` that maps each single ball-supported operator `O`
(on `B_Λ(x, r₁)`) to a shell-weighted operator around `x` with constant `C_Φ * e^{(lam + δ) * r₁}`
(`δ ≥ 0`) maps any `HasAllShellWeights` operator `X` to a `HasShellWeights` operator at rate `lam`. -/
theorem flatten_linear_ball_to_shells {D d : ℕ} {Λ : Finset (Site D)}
    {J : Type*} [Fintype J]
    (Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ)
    (centers : J → Site D) (weights : J → ℝ) (hw : ∀ j, 0 ≤ weights j)
    {profile : ℝ → ℝ}
    {C_Φ lam δ : ℝ} (hCΦ : 0 ≤ C_Φ) (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hprof : 0 ≤ profile (lam + δ + 1))
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasAllShellWeights centers weights profile X)
    (hΦ_ball : ∀ (x : Site D) (r₁ : ℕ) (O : Matrix (Config Λ d) (Config Λ d) ℂ),
      SupportedOn (Λ.filter fun y => siteDist y x ≤ r₁) O →
      HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O)
        (C_Φ * Real.exp ((lam + δ) * (r₁ : ℝ))) lam (Φ O)) :
    HasShellWeights centers weights
      (C_Φ * (1 / (1 - Real.exp (-1))) * profile (lam + δ + 1)) lam (Φ X) :=
  flatten_linear_ball_to_shells_step Φ centers weights hw hCΦ hlam hδ zero_lt_one hprof hX hΦ_ball

/-- Polynomial-support variant of `flatten_linear_ball_to_shells`, absorbing `(1 + r₁)^D` while
still evaluating `profile` at `lam + δ + 1`. -/
theorem flatten_linear_ball_poly_to_shells {D d : ℕ} {Λ : Finset (Site D)}
    {J : Type*} [Fintype J]
    (Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ)
    (centers : J → Site D) (weights : J → ℝ) (hw : ∀ j, 0 ≤ weights j)
    {profile : ℝ → ℝ}
    {C_Φ lam δ : ℝ} (hCΦ : 0 ≤ C_Φ) (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hprof : 0 ≤ profile (lam + δ + 1))
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasAllShellWeights centers weights profile X)
    (hΦ_ball : ∀ (x : Site D) (r₁ : ℕ) (O : Matrix (Config Λ d) (Config Λ d) ℂ),
      SupportedOn (Λ.filter fun y => siteDist y x ≤ r₁) O →
      HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O)
        (C_Φ * (1 + (r₁ : ℝ)) ^ D * Real.exp ((lam + δ) * (r₁ : ℝ))) lam (Φ O)) :
    HasShellWeights centers weights
      ((C_Φ * (2 * (D : ℝ) + 1) ^ D) * (1 / (1 - Real.exp (-(1 / 2 : ℝ)))) *
        profile (lam + δ + 1))
      lam (Φ X) := by
  have hstep_eq : lam + (δ + 1 / 2) + (1 / 2 : ℝ) = lam + δ + 1 := by ring
  have hres := flatten_linear_ball_to_shells_step
    (C_Φ := C_Φ * (2 * (D : ℝ) + 1) ^ D) (δ := δ + 1 / 2) (ε := 1 / 2)
    Φ centers weights hw (by positivity) hlam (by linarith) (by norm_num)
    (by rwa [hstep_eq]) hX fun x r₁ O hO =>
      (hΦ_ball x r₁ O hO).mono_const (fun _ => norm_nonneg O) (by
        calc C_Φ * (1 + (r₁ : ℝ)) ^ D * Real.exp ((lam + δ) * (r₁ : ℝ))
            ≤ C_Φ * ((2 * (D : ℝ) + 1) ^ D * Real.exp ((1 / 2 : ℝ) * (r₁ : ℝ))) *
                Real.exp ((lam + δ) * (r₁ : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (poly_one_add_le_mul_exp_half D r₁) hCΦ)
                (Real.exp_nonneg _)
          _ = (C_Φ * (2 * (D : ℝ) + 1) ^ D) *
                (Real.exp ((1 / 2 : ℝ) * (r₁ : ℝ)) * Real.exp ((lam + δ) * (r₁ : ℝ))) := by ring
          _ = (C_Φ * (2 * (D : ℝ) + 1) ^ D) * Real.exp ((lam + (δ + 1 / 2)) * (r₁ : ℝ)) := by
              rw [← Real.exp_add]; congr 2; ring)
  rwa [hstep_eq] at hres

/-- Single-ball commutator bound with a local Hamiltonian `H`: `[H.total, O]` is supported in
`B_Λ(x, r + R_H)` with `‖[H.total, O]‖ ≤ 2 * J_H * maxDeg * (2 r + 1)^D * ‖O‖`. -/
lemma comm_localHamiltonian_ball {D d R_H maxDeg : ℕ} {J_H : ℝ} (hJH : 0 ≤ J_H)
    {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
    (hrange : H.range ≤ R_H) (hstr : H.strength ≤ J_H) (hdeg : H.maxDegree ≤ maxDeg)
    (x : Site D) (r : ℕ) (O : Matrix (Config Λ d) (Config Λ d) ℂ)
    (hO : SupportedOn (Λ.filter fun y => siteDist y x ≤ r) O) :
    SupportedOn (Λ.filter fun y => siteDist y x ≤ r + R_H) (H.total * O - O * H.total) ∧
    opNorm (H.total * O - O * H.total) ≤
      2 * J_H * (maxDeg : ℝ) * ((2 * r + 1 : ℝ) ^ D) * opNorm O := by
  classical
  let B_r := Λ.filter (fun y => siteDist y x ≤ r)
  let B_out := Λ.filter (fun y => siteDist y x ≤ r + R_H)
  let T := Finset.univ.filter (fun k : Fin H.numTerms => ¬ Disjoint (H.supp k) B_r)
  have heq : H.total * O - O * H.total = ∑ k ∈ T, (H.term k * O - O * H.term k) := by
    unfold LocalHamiltonian.total
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin H.numTerms => ¬ Disjoint (H.supp k) B_r)]
    have hvan : ∑ k ∈ Finset.univ.filter
        (fun k : Fin H.numTerms => ¬ ¬ Disjoint (H.supp k) B_r),
        (H.term k * O - O * H.term k) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hdisj : Disjoint (H.supp k) B_r := by
        have := (Finset.mem_filter.mp hk).2; tauto
      rw [SupportedOn.commute_of_disjoint (H.term_supp k) hO hdisj, sub_self]
    rw [hvan, add_zero]
  have hT_supp : ∀ k ∈ T, H.supp k ⊆ B_out := by
    intro k hk
    have hnd : ¬ Disjoint (H.supp k) B_r := (Finset.mem_filter.mp hk).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨y, hyk, hyB⟩
    have hyd : siteDist y x ≤ r := (Finset.mem_filter.mp hyB).2
    intro z hzk
    refine Finset.mem_filter.mpr ⟨H.supp_sub k hzk, ?_⟩
    calc siteDist z x ≤ siteDist z y + siteDist y x := siteDist_triangle z y x
      _ ≤ H.range + r := Nat.add_le_add (H.supp_diam k z hzk y hyk) hyd
      _ ≤ r + R_H := by omega
  have hT_card : T.card ≤ maxDeg * (2 * r + 1) ^ D := by
    have hsub : T ⊆ B_r.biUnion (fun y => Finset.univ.filter fun k : Fin H.numTerms => y ∈ H.supp k) := by
      intro k hk
      have hnd : ¬ Disjoint (H.supp k) B_r := (Finset.mem_filter.mp hk).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨y, hyk, hyB⟩
      exact Finset.mem_biUnion.mpr ⟨y, hyB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyk⟩⟩
    calc T.card ≤ (B_r.biUnion (fun y => Finset.univ.filter fun k => y ∈ H.supp k)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ B_r, (Finset.univ.filter fun k : Fin H.numTerms => y ∈ H.supp k).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ B_r, maxDeg :=
          Finset.sum_le_sum fun y hy => (H.degree_bound y (Finset.mem_filter.mp hy).1).trans hdeg
      _ = B_r.card * maxDeg := by simp
      _ ≤ (2 * r + 1) ^ D * maxDeg := Nat.mul_le_mul_right _ (card_ball_le Λ x r)
      _ = maxDeg * (2 * r + 1) ^ D := Nat.mul_comm _ _
  rw [heq]
  constructor
  · refine SupportedOn.sum T B_out _ fun k hk => ?_
    have htk : SupportedOn B_out (H.term k) := SupportedOn.mono (hT_supp k hk) (H.term_supp k)
    have hO' : SupportedOn B_out O := SupportedOn.mono (by
      intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyΛ, hyd⟩
      exact Finset.mem_filter.mpr ⟨hyΛ, by omega⟩) hO
    exact (htk.mul_same hO').sub (hO'.mul_same htk)
  · calc opNorm (∑ k ∈ T, (H.term k * O - O * H.term k))
        ≤ ∑ k ∈ T, opNorm (H.term k * O - O * H.term k) := norm_sum_le _ _
      _ ≤ ∑ _k ∈ T, (2 * J_H * opNorm O) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk_norm : opNorm (H.term k) ≤ J_H := (H.term_norm k).trans hstr
          unfold opNorm at hk_norm ⊢
          calc ‖H.term k * O - O * H.term k‖
              ≤ ‖H.term k * O‖ + ‖O * H.term k‖ := norm_sub_le _ _
            _ ≤ ‖H.term k‖ * ‖O‖ + ‖O‖ * ‖H.term k‖ :=
                add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
            _ = 2 * ‖H.term k‖ * ‖O‖ := by ring
            _ ≤ 2 * J_H * ‖O‖ := by gcongr
      _ = (T.card : ℝ) * (2 * J_H * opNorm O) := by simp
      _ ≤ ((maxDeg : ℝ) * ((2 * r + 1 : ℝ) ^ D)) * (2 * J_H * opNorm O) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by norm_num) hJH) (norm_nonneg O))
          have hcast : (T.card : ℝ) ≤ ((maxDeg * (2 * r + 1) ^ D : ℕ) : ℝ) := by
            exact_mod_cast hT_card
          refine hcast.trans (le_of_eq ?_)
          push_cast; ring
      _ = 2 * J_H * (maxDeg : ℝ) * ((2 * r + 1 : ℝ) ^ D) * opNorm O := by ring

/-- Local-Hamiltonian commutator preserves `HasAllShellWeights`. -/
theorem lr_comm_of_localHamiltonian {D d R_H maxDeg : ℕ} {J_H : ℝ} (hJH : 0 ≤ J_H)
    {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
    (hrange : H.range ≤ R_H) (hstr : H.strength ≤ J_H) (hdeg : H.maxDegree ≤ maxDeg)
    {J : Type*} [Fintype J] (centers : J → Site D) (weights : J → ℝ) (hw : ∀ j, 0 ≤ weights j)
    {profile : ℝ → ℝ} (hprof : ∀ μ, 0 < μ → 0 < profile μ)
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasAllShellWeights centers weights profile X) :
    HasAllShellWeights centers weights
      (fun lam => (2 * (J_H + 1) * ((maxDeg : ℝ) + 1) * (2 * (D : ℝ) + 1) ^ D *
        Real.exp (lam * (R_H : ℝ))) * (1 / (1 - Real.exp (-1))) * profile (lam + 2))
      (H.total * X - X * H.total) := by
  intro lam hlam
  let Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
    { toFun := fun M => H.total * M - M * H.total
      map_add' := fun M₁ M₂ => by simp [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c M => by simp [smul_sub] }
  let C_Φ := 2 * (J_H + 1) * ((maxDeg : ℝ) + 1) * (2 * (D : ℝ) + 1) ^ D *
    Real.exp (lam * (R_H : ℝ))
  have hCΦ_nn : 0 ≤ C_Φ := by dsimp only [C_Φ]; positivity
  have hlam2 : lam + 1 + 1 = lam + 2 := by ring
  have hball : ∀ (x : Site D) (r₁ : ℕ) (O : Matrix (Config Λ d) (Config Λ d) ℂ),
      SupportedOn (Λ.filter fun y => siteDist y x ≤ r₁) O →
      HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O)
        (C_Φ * Real.exp ((lam + 1) * (r₁ : ℝ))) lam (Φ O) := by
    intro x r₁ O hO
    rcases comm_localHamiltonian_ball hJH H hrange hstr hdeg x r₁ O hO with ⟨hsupp, hnorm⟩
    refine ⟨r₁ + R_H, fun _ k => if k.val = r₁ + R_H then Φ O else 0, ?_, ?_, ?_⟩
    · simp only [Fintype.sum_unique]
      rw [Finset.sum_eq_single ⟨r₁ + R_H, Nat.lt_succ_self _⟩]
      · simp
      · intro k _ hk
        have hne : k.val ≠ r₁ + R_H := fun heq => hk (Fin.ext heq)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro _ k
      dsimp only
      split_ifs with hk
      · rw [hk]; exact hsupp
      · exact SupportedOn.zero _
    · intro _ k
      dsimp only
      split_ifs with hk
      · rw [hk]
        have hpoly := poly_ball_mul_exp_neg_le D r₁
        have hpoly' : ((2 * r₁ + 1 : ℝ) ^ D) ≤ (2 * (D : ℝ) + 1) ^ D * Real.exp (r₁ : ℝ) := by
          calc ((2 * r₁ + 1 : ℝ) ^ D)
              = (((2 * r₁ + 1 : ℝ) ^ D) * Real.exp (-(r₁ : ℝ))) * Real.exp (r₁ : ℝ) := by
                rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            _ ≤ (2 * (D : ℝ) + 1) ^ D * Real.exp (r₁ : ℝ) :=
                mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
        have h1 : 2 * J_H * (maxDeg : ℝ) * ((2 * r₁ + 1 : ℝ) ^ D) * opNorm O ≤
            2 * (J_H + 1) * ((maxDeg : ℝ) + 1) * ((2 * (D : ℝ) + 1) ^ D * Real.exp (r₁ : ℝ)) *
              opNorm O := by
          have hJ1 : J_H ≤ J_H + 1 := by linarith
          have hm1 : (maxDeg : ℝ) ≤ (maxDeg : ℝ) + 1 := by linarith
          have hOnn : 0 ≤ opNorm O := norm_nonneg O
          gcongr
        refine (hnorm.trans h1).trans (le_of_eq ?_)
        dsimp only [C_Φ]
        rw [Nat.cast_add]
        have hexp : Real.exp (r₁ : ℝ) =
            Real.exp (lam * (R_H : ℝ)) * Real.exp ((lam + 1) * (r₁ : ℝ)) *
              Real.exp (-(lam * ((r₁ : ℝ) + (R_H : ℝ)))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      · change ‖(0 : Matrix _ _ ℂ)‖ ≤ _
        rw [norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCΦ_nn (Real.exp_nonneg _)) (norm_nonneg O))
          (Real.exp_nonneg _)
  have hres := flatten_linear_ball_to_shells (C_Φ := C_Φ) (δ := 1) Φ centers weights hw
    hCΦ_nn hlam zero_le_one (hprof _ (by linarith)).le hX hball
  rw [hlam2] at hres
  exact hres

/-- Real-time Heisenberg evolution `e^{i s H} X e^{-i s H}`. -/
noncomputable def heisEvol {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (s : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H) * X *
    NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H)

/-- All-rate Lieb–Robinson propagation on `HasAllShellWeights` operators. -/
theorem lr_realtime_allShells {D d p R_H maxDeg m_loc : ℕ} {J_H : ℝ}
    (hLoc : GoILocalityInputs D d p R_H maxDeg m_loc J_H)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ C_LR' v_LR : ℝ, 0 < C_LR' ∧ 0 < v_LR ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        ∀ {J : Type*} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
          (∀ j, 0 ≤ weights j) →
          ∀ (profile : ℝ → ℝ), (0 ≤ profile (lam + 1)) →
          ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ) (s : ℝ),
            HasAllShellWeights centers weights profile X →
            HasShellWeights centers weights
              (C_LR' * Real.exp (v_LR * |s|) * profile (lam + 1)) lam
              (heisEvol H.total s X) := by
  rcases hLoc.lr_realtime_ball lam hlam with ⟨C_LR, v_LR, hCLR, hvLR, hball⟩
  have h1e : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨C_LR * (2 * (D : ℝ) + 1) ^ D * (1 / (1 - Real.exp (-(1 / 2 : ℝ)))), v_LR,
    by positivity, hvLR, ?_⟩
  intro Λ H hrange hstr hdeg J _ centers weights hw profile hprof X s hX
  let Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
    { toFun := heisEvol H.total s
      map_add' := fun M₁ M₂ => by unfold heisEvol; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by unfold heisEvol; simp }
  have hres := flatten_linear_ball_poly_to_shells (δ := 0) Φ centers weights hw
    (C_Φ := C_LR * Real.exp (v_LR * |s|)) (by positivity) hlam le_rfl
    (by simpa using hprof) hX fun x r₁ O hO => by
      have hb := hball H hrange hstr hdeg x r₁ O s hO
      have heq : C_LR * (1 + (r₁ : ℝ)) ^ D * Real.exp (v_LR * |s| + lam * (r₁ : ℝ)) =
          (C_LR * Real.exp (v_LR * |s|)) * (1 + (r₁ : ℝ)) ^ D * Real.exp ((lam + 0) * (r₁ : ℝ)) := by
        rw [Real.exp_add, add_zero]; ring
      rwa [heq] at hb
  have hCeq : ((C_LR * Real.exp (v_LR * |s|)) * (2 * (D : ℝ) + 1) ^ D) *
        (1 / (1 - Real.exp (-(1 / 2 : ℝ)))) * profile (lam + 0 + 1) =
      (C_LR * (2 * (D : ℝ) + 1) ^ D * (1 / (1 - Real.exp (-(1 / 2 : ℝ))))) *
        Real.exp (v_LR * |s|) * profile (lam + 1) := by
    rw [add_zero]; ring
  rwa [hCeq] at hres

/-! ### Phase 2B: Gaussian Fourier representations, spectral multiplier shell bounds, and canonical field admissibility -/

lemma HasShellWeights.mono_weight {D d : ℕ} {Λ : Finset (Site D)} {J : Type*} [Fintype J]
    {centers : J → Site D} {weights₁ weights₂ : J → ℝ}
    {C K lam : ℝ} (hC : 0 ≤ C) (hw : ∀ j, weights₁ j ≤ K * weights₂ j)
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasShellWeights centers weights₁ C lam X) :
    HasShellWeights centers weights₂ (C * K) lam X := by
  rcases hX with ⟨R, sh, rfl, hsupp, hbd⟩
  refine ⟨R, sh, rfl, hsupp, fun j r => (hbd j r).trans ?_⟩
  calc C * weights₁ j * Real.exp (-(lam * (r.val : ℝ)))
      ≤ C * (K * weights₂ j) * Real.exp (-(lam * (r.val : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw j) hC) (Real.exp_nonneg _)
    _ = (C * K) * weights₂ j * Real.exp (-(lam * (r.val : ℝ))) := by ring

lemma SupportedOn.condExp_hasShellWeights {D d : ℕ} {Λ : Finset (Site D)} (hd : 0 < d)
    (S : Finset (Site D)) {J : Type*} [Fintype J]
    {centers : J → Site D} {weights : J → ℝ} {C lam : ℝ}
    {X : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasShellWeights centers weights C lam X) :
    HasShellWeights centers weights C lam (condExp S X) := by
  rcases hX with ⟨R, sh, rfl, hsupp, hbd⟩
  refine ⟨R, fun j r => condExp S (sh j r), ?_, ?_, ?_⟩
  · rw [condExp_sum]
    exact Finset.sum_congr rfl fun j _ => condExp_sum _ _ _
  · intro j r
    exact (hsupp j r).condExp_of_supportedOn S
  · intro j r
    exact (opNorm_condExp_le hd S (sh j r)).trans (hbd j r)

/-- Commutator `[X, Y]` of two `HasAllShellWeights` operators has `HasAllShellWeights` centered at
`X`'s centers with `lam`-independent decayed weights. -/
theorem HasAllShellWeights.comm_left {D d : ℕ} {Λ : Finset (Site D)}
    {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {c₁ : J₁ → Site D} {w₁ : J₁ → ℝ} {p₁ : ℝ → ℝ}
    {c₂ : J₂ → Site D} {w₂ : J₂ → ℝ} {p₂ : ℝ → ℝ}
    (hw₁ : ∀ j, 0 ≤ w₁ j) (hw₂ : ∀ k, 0 ≤ w₂ k)
    (hp₁ : ∀ μ, 0 < μ → 0 ≤ p₁ μ) (hp₂ : ∀ μ, 0 < μ → 0 ≤ p₂ μ)
    {X Y : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hX : HasAllShellWeights c₁ w₁ p₁ X) (hY : HasAllShellWeights c₂ w₂ p₂ Y) :
    HasAllShellWeights c₁
      (fun j => w₁ j * ∑ k : J₂, w₂ k * Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2)))
      (fun lam => 2 * p₁ (lam + 2) * p₂ (2 * lam + 3) / (1 - Real.exp (-1)) ^ 2)
      (X * Y - Y * X) := by
  intro lam hlam
  have h1 : 0 < lam + 2 := by linarith
  have h2 : 0 < 2 * lam + 3 := by linarith
  rcases hX (lam + 2) h1 with ⟨R₁, sh₁, rfl, hsupp₁, hbd₁⟩
  rcases hY (2 * lam + 3) h2 with ⟨R₂, sh₂, rfl, hsupp₂, hbd₂⟩
  let R := R₁ + 2 * R₂
  let sh : J₁ → Fin (R + 1) → Matrix (Config Λ d) (Config Λ d) ℂ := fun j r =>
    ∑ k : J₂,
      ∑ p ∈ Finset.univ.filter (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) =>
          p.1.val + 2 * p.2.val = r.val ∧ siteDist (c₁ j) (c₂ k) ≤ p.1.val + p.2.val),
        (sh₁ j p.1 * sh₂ k p.2 - sh₂ k p.2 * sh₁ j p.1)
  refine ⟨R, sh, ?_, ?_, ?_⟩
  · have hexpand : (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), sh₁ j r₁) *
        (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), sh₂ k r₂) -
        (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), sh₂ k r₂) *
        (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), sh₁ j r₁) =
        ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
          (sh₁ j r₁ * sh₂ k r₂ - sh₂ k r₂ * sh₁ j r₁) := by
      have hm1 : (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), sh₁ j r₁) *
          (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), sh₂ k r₂) =
          ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
            sh₁ j r₁ * sh₂ k r₂ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        trans ∑ r₁ : Fin (R₁ + 1), ∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), sh₁ j r₁ * sh₂ k r₂
        · refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        · exact Finset.sum_comm
      have hm2 : (∑ k : J₂, ∑ r₂ : Fin (R₂ + 1), sh₂ k r₂) *
          (∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), sh₁ j r₁) =
          ∑ j : J₁, ∑ k : J₂, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
            sh₂ k r₂ * sh₁ j r₁ := by
        rw [Finset.sum_mul]
        trans ∑ k : J₂, ∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
            sh₂ k r₂ * sh₁ j r₁
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          trans ∑ r₂ : Fin (R₂ + 1), ∑ j : J₁, ∑ r₁ : Fin (R₁ + 1), sh₂ k r₂ * sh₁ j r₁
          · refine Finset.sum_congr rfl fun r₂ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hm1, hm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r₁ _ => by rw [Finset.sum_sub_distrib]
    rw [hexpand]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [sh]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    trans ∑ p : Fin (R₁ + 1) × Fin (R₂ + 1),
        (sh₁ j p.1 * sh₂ k p.2 - sh₂ k p.2 * sh₁ j p.1)
    · rw [Fintype.sum_prod_type]
    · have hvanish : ∑ p : Fin (R₁ + 1) × Fin (R₂ + 1),
            (sh₁ j p.1 * sh₂ k p.2 - sh₂ k p.2 * sh₁ j p.1) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) =>
              siteDist (c₁ j) (c₂ k) ≤ p.1.val + p.2.val),
            (sh₁ j p.1 * sh₂ k p.2 - sh₂ k p.2 * sh₁ j p.1) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
        have hdisj := disjoint_balls_of_lt_siteDist Λ hp
        rw [SupportedOn.commute_of_disjoint (hsupp₁ j p.1) (hsupp₂ k p.2) hdisj, sub_self]
      rw [hvanish]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) =>
            siteDist (c₁ j) (c₂ k) ≤ p.1.val + p.2.val))
        (t := (Finset.univ : Finset (Fin (R + 1))))
        (f := fun p : Fin (R₁ + 1) × Fin (R₂ + 1) =>
          sh₁ j p.1 * sh₂ k p.2 - sh₂ k p.2 * sh₁ j p.1)
        (g := fun p : Fin (R₁ + 1) × Fin (R₂ + 1) =>
          (⟨p.1.val + 2 * p.2.val, by omega⟩ : Fin (R + 1)))
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp [Fin.ext_iff, and_comm]
  · intro j r
    refine SupportedOn.sum _ _ _ fun k _ => SupportedOn.sum _ _ _ fun p hp => ?_
    rcases (Finset.mem_filter.mp hp).2 with ⟨hpr, hdist⟩
    have hsub₁ : (Λ.filter fun y => siteDist y (c₁ j) ≤ p.1.val) ⊆
        (Λ.filter fun y => siteDist y (c₁ j) ≤ r.val) := by
      intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyΛ, hd1⟩
      exact Finset.mem_filter.mpr ⟨hyΛ, by omega⟩
    have hsub₂ : (Λ.filter fun y => siteDist y (c₂ k) ≤ p.2.val) ⊆
        (Λ.filter fun y => siteDist y (c₁ j) ≤ r.val) := by
      intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyΛ, hd2⟩
      refine Finset.mem_filter.mpr ⟨hyΛ, ?_⟩
      have htri := siteDist_triangle y (c₂ k) (c₁ j)
      rw [siteDist_symm (c₂ k) (c₁ j)] at htri
      omega
    have hs1 := SupportedOn.mono hsub₁ (hsupp₁ j p.1)
    have hs2 := SupportedOn.mono hsub₂ (hsupp₂ k p.2)
    exact (hs1.mul_same hs2).sub (hs2.mul_same hs1)
  · intro j r
    dsimp only [sh]
    calc opNorm (∑ k : J₂, ∑ p ∈ Finset.univ.filter (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) =>
            p.1.val + 2 * p.2.val = r.val ∧ siteDist (c₁ j) (c₂ k) ≤ p.1.val + p.2.val),
            (sh₁ j p.1 * sh₂ k p.2 - sh₂ k p.2 * sh₁ j p.1))
        ≤ ∑ k : J₂, ∑ p ∈ Finset.univ.filter (fun p : Fin (R₁ + 1) × Fin (R₂ + 1) =>
            p.1.val + 2 * p.2.val = r.val ∧ siteDist (c₁ j) (c₂ k) ≤ p.1.val + p.2.val),
            (2 * p₁ (lam + 2) * p₂ (2 * lam + 3) * w₁ j *
              (w₂ k * Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2))) *
              Real.exp (-(lam * (r.val : ℝ))) *
              (Real.exp (-(p.1.val : ℝ)) * Real.exp (-(p.2.val : ℝ)))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          rcases (Finset.mem_filter.mp hp).2 with ⟨hpr, hdist⟩
          have hprR : (p.1.val : ℝ) + 2 * (p.2.val : ℝ) = (r.val : ℝ) := by exact_mod_cast hpr
          have hdistR : (siteDist (c₁ j) (c₂ k) : ℝ) ≤ (p.1.val : ℝ) + (p.2.val : ℝ) := by
            exact_mod_cast hdist
          have hcomm_norm : opNorm (sh₁ j p.1 * sh₂ k p.2 - sh₂ k p.2 * sh₁ j p.1) ≤
              2 * (opNorm (sh₁ j p.1) * opNorm (sh₂ k p.2)) := by
            unfold opNorm
            calc ‖sh₁ j p.1 * sh₂ k p.2 - sh₂ k p.2 * sh₁ j p.1‖
                ≤ ‖sh₁ j p.1 * sh₂ k p.2‖ + ‖sh₂ k p.2 * sh₁ j p.1‖ := norm_sub_le _ _
              _ ≤ ‖sh₁ j p.1‖ * ‖sh₂ k p.2‖ + ‖sh₂ k p.2‖ * ‖sh₁ j p.1‖ :=
                  add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
              _ = 2 * (‖sh₁ j p.1‖ * ‖sh₂ k p.2‖) := by ring
          have hmul := mul_le_mul (hbd₁ j p.1) (hbd₂ k p.2) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (hp₁ _ h1) (hw₁ j)) (Real.exp_nonneg _))
          refine (hcomm_norm.trans (mul_le_mul_of_nonneg_left hmul (by norm_num))).trans ?_
          have hexp_le : Real.exp (-((lam + 2) * (p.1.val : ℝ))) *
              Real.exp (-((2 * lam + 3) * (p.2.val : ℝ))) ≤
              Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2)) *
                Real.exp (-(lam * (r.val : ℝ))) *
                (Real.exp (-(p.1.val : ℝ)) * Real.exp (-(p.2.val : ℝ))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hlam_r : lam * (r.val : ℝ) =
                lam * (p.1.val : ℝ) + 2 * lam * (p.2.val : ℝ) := by
              rw [← hprR]; ring
            have : (0 : ℝ) ≤ (p.1.val : ℝ) := Nat.cast_nonneg _
            have : (0 : ℝ) ≤ (p.2.val : ℝ) := Nat.cast_nonneg _
            linarith
          calc 2 * ((p₁ (lam + 2) * w₁ j * Real.exp (-((lam + 2) * (p.1.val : ℝ)))) *
                (p₂ (2 * lam + 3) * w₂ k * Real.exp (-((2 * lam + 3) * (p.2.val : ℝ)))))
              = (2 * p₁ (lam + 2) * p₂ (2 * lam + 3) * w₁ j * w₂ k) *
                  (Real.exp (-((lam + 2) * (p.1.val : ℝ))) *
                    Real.exp (-((2 * lam + 3) * (p.2.val : ℝ)))) := by ring
            _ ≤ (2 * p₁ (lam + 2) * p₂ (2 * lam + 3) * w₁ j * w₂ k) *
                  (Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2)) *
                    Real.exp (-(lam * (r.val : ℝ))) *
                    (Real.exp (-(p.1.val : ℝ)) * Real.exp (-(p.2.val : ℝ)))) := by
                refine mul_le_mul_of_nonneg_left hexp_le ?_
                have := hp₁ _ h1; have := hp₂ _ h2; have := hw₁ j; have := hw₂ k; positivity
            _ = _ := by ring
      _ ≤ ∑ k : J₂, ∑ p : Fin (R₁ + 1) × Fin (R₂ + 1),
            (2 * p₁ (lam + 2) * p₂ (2 * lam + 3) * w₁ j *
              (w₂ k * Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2))) *
              Real.exp (-(lam * (r.val : ℝ))) *
              (Real.exp (-(p.1.val : ℝ)) * Real.exp (-(p.2.val : ℝ)))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ?_
          have := hp₁ _ h1; have := hp₂ _ h2; have := hw₁ j; have := hw₂ k; positivity
      _ ≤ (2 * p₁ (lam + 2) * p₂ (2 * lam + 3) / (1 - Real.exp (-1)) ^ 2) *
            (w₁ j * ∑ k : J₂, w₂ k * Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2))) *
            Real.exp (-(lam * (r.val : ℝ))) := by
          have hg1 := sum_fin_exp_neg_le zero_lt_one R₁
          have hg2 := sum_fin_exp_neg_le zero_lt_one R₂
          have h1q : 0 < 1 - Real.exp (-1) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
          have hprod_le : ∑ p : Fin (R₁ + 1) × Fin (R₂ + 1),
              Real.exp (-(p.1.val : ℝ)) * Real.exp (-(p.2.val : ℝ)) ≤
              1 / (1 - Real.exp (-1)) ^ 2 := by
            rw [Fintype.sum_prod_type]
            have hrew : (∑ r₁ : Fin (R₁ + 1), ∑ r₂ : Fin (R₂ + 1),
                Real.exp (-(r₁.val : ℝ)) * Real.exp (-(r₂.val : ℝ))) =
                (∑ r₁ : Fin (R₁ + 1), Real.exp (-(1 * (r₁.val : ℝ)))) *
                  (∑ r₂ : Fin (R₂ + 1), Real.exp (-(1 * (r₂.val : ℝ)))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              rw [← Finset.mul_sum]; simp [one_mul]
            rw [hrew]
            calc _ ≤ (1 / (1 - Real.exp (-1))) * (1 / (1 - Real.exp (-1))) :=
                  mul_le_mul hg1 hg2 (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity)
              _ = 1 / (1 - Real.exp (-1)) ^ 2 := by field_simp
          trans (∑ k : J₂, (2 * p₁ (lam + 2) * p₂ (2 * lam + 3) * w₁ j *
              (w₂ k * Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2))) *
              Real.exp (-(lam * (r.val : ℝ))))) *
              (∑ p : Fin (R₁ + 1) × Fin (R₂ + 1),
                Real.exp (-(p.1.val : ℝ)) * Real.exp (-(p.2.val : ℝ)))
          · rw [Finset.sum_mul]
            exact le_of_eq (Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm)
          · have hK_nn : 0 ≤ ∑ k : J₂, (2 * p₁ (lam + 2) * p₂ (2 * lam + 3) * w₁ j *
                (w₂ k * Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2))) *
                Real.exp (-(lam * (r.val : ℝ)))) := by
              refine Finset.sum_nonneg fun k _ => ?_
              have := hp₁ _ h1; have := hp₂ _ h2; have := hw₁ j; have := hw₂ k; positivity
            refine (mul_le_mul_of_nonneg_left hprod_le hK_nn).trans (le_of_eq ?_)
            have hpull : ∑ k : J₂, (2 * p₁ (lam + 2) * p₂ (2 * lam + 3) * w₁ j *
                (w₂ k * Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2))) *
                Real.exp (-(lam * (r.val : ℝ)))) =
                (2 * p₁ (lam + 2) * p₂ (2 * lam + 3) * w₁ j *
                  Real.exp (-(lam * (r.val : ℝ)))) *
                  ∑ k : J₂, w₂ k * Real.exp (-((siteDist (c₁ j) (c₂ k) : ℝ) / 2)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
            rw [hpull]; ring

lemma opNorm_le_one_of_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) : opNorm W ≤ 1 := by
  rw [opNorm_le_iff_sum_sq W zero_le_one]
  intro v
  have hsum : ∀ u : n → ℂ, ∑ i : n, ‖u i‖ ^ 2 = (star u ⬝ᵥ u).re := by
    intro u
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := Complex.conj_mul' (u i)
    rw [← Complex.ofReal_pow] at hc
    symm
    change ((starRingEnd ℂ) (u i) * u i).re = ‖u i‖ ^ 2
    rw [hc, Complex.ofReal_re]
  rw [one_pow, one_mul, hsum (W *ᵥ v), hsum v]
  have hdot : star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hW, Matrix.vecMul_one]
  rw [hdot]

lemma exp_imag_smul_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (s : ℝ) :
    NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H) =
      (hH.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => Complex.exp (Complex.I * (s : ℂ) * (hH.eigenvalues i : ℂ))) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let uU : (Matrix n n ℂ)ˣ :=
    ⟨U, Uᴴ, Unitary.coe_mul_star_self hH.eigenvectorUnitary,
      Unitary.coe_star_mul_self hH.eigenvectorUnitary⟩
  have hH_eq : (((s : ℝ) : ℂ) * Complex.I) • H =
      (↑uU : Matrix n n ℂ) *
        diagonal (fun i => Complex.I * (s : ℂ) * (hH.eigenvalues i : ℂ)) *
        (↑(uU⁻¹) : Matrix n n ℂ) := by
    have hspec := hH.spectral_theorem
    conv_lhs => rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, uU, U, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal, star_eq_conjTranspose]
    change (((s : ℝ) : ℂ) * Complex.I) • ((hH.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ) = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      ring
    · simp [hij]
  rw [hH_eq, Matrix.exp_units_conj uU, Matrix.exp_diagonal]
  congr 1; congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  · simp [hij]

lemma heisEvol_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (s : ℝ) (X : Matrix n n ℂ) :
    let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
    let M : Matrix n n ℂ := Uᴴ * X * U
    heisEvol H s X =
      U * (Matrix.of fun a b =>
        Complex.exp (Complex.I * (s : ℂ) *
          (((hH.eigenvalues a - hH.eigenvalues b : ℝ) : ℂ))) * M a b) * Uᴴ := by
  intro U M
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  unfold heisEvol
  rw [exp_imag_smul_spectral hH s]
  have hneg : (((-s : ℝ) : ℂ) * Complex.I) • H = (((( -s : ℝ) : ℂ) * Complex.I) • H) := rfl
  rw [exp_imag_smul_spectral hH (-s)]
  have hX : X = U * M * Uᴴ := by
    dsimp only [M]
    calc X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * X * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs => arg 1; arg 2; rw [hX]
  let d₁ : n → ℂ := fun i => Complex.exp (Complex.I * (s : ℂ) * (hH.eigenvalues i : ℂ))
  let d₂ : n → ℂ := fun i => Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (hH.eigenvalues i : ℂ))
  change (U * diagonal d₁ * Uᴴ) * (U * M * Uᴴ) * (U * diagonal d₂ * Uᴴ) = _
  have hsimp : (U * diagonal d₁ * Uᴴ) * (U * M * Uᴴ) * (U * diagonal d₂ * Uᴴ) =
      U * (diagonal d₁ * M * diagonal d₂) * Uᴴ := by
    calc (U * diagonal d₁ * Uᴴ) * (U * M * Uᴴ) * (U * diagonal d₂ * Uᴴ)
        = U * (diagonal d₁ * ((Uᴴ * U) * M * ((Uᴴ * U) * diagonal d₂))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal d₁ * M * diagonal d₂) * Uᴴ := by
          rw [hUstarU, Matrix.one_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [hsimp]
  congr 1; congr 1
  ext a b
  simp only [diagonal_mul, mul_diagonal, Matrix.of_apply, d₁, d₂]
  calc Complex.exp (Complex.I * (s : ℂ) * (hH.eigenvalues a : ℂ)) * M a b *
        Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (hH.eigenvalues b : ℂ))
      = (Complex.exp (Complex.I * (s : ℂ) * (hH.eigenvalues a : ℂ)) *
          Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (hH.eigenvalues b : ℂ))) * M a b := by ring
    _ = Complex.exp (Complex.I * (s : ℂ) *
          (((hH.eigenvalues a - hH.eigenvalues b : ℝ) : ℂ))) * M a b := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

lemma opNorm_heisEvol_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (s : ℝ) (X : Matrix n n ℂ) :
    opNorm (heisEvol H s X) ≤ opNorm X := by
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hunit : ∀ t : ℝ,
      let W := NormedSpace.exp ((((t : ℝ) : ℂ) * Complex.I) • H)
      Wᴴ * W = 1 := by
    intro t W
    dsimp only [W]
    rw [exp_imag_smul_spectral hH t]
    let d_t : n → ℂ := fun i => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))
    change (U * diagonal d_t * Uᴴ)ᴴ * (U * diagonal d_t * Uᴴ) = 1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
    calc (U * (diagonal (star d_t) * Uᴴ)) * (U * diagonal d_t * Uᴴ)
        = U * ((diagonal (star d_t) * ((Uᴴ * U) * diagonal d_t)) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = U * ((diagonal (star d_t) * diagonal d_t) * Uᴴ) := by
          rw [hUstarU, Matrix.one_mul]
      _ = U * (1 * Uᴴ) := by
          congr 2
          rw [diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [diagonal_apply_eq, one_apply_eq, Pi.star_apply, d_t, Complex.star_def,
              ← Complex.exp_conj, ← Complex.exp_add]
            have : (starRingEnd ℂ) (Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ)) +
                Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ) = 0 := by
              simp
            rw [this, Complex.exp_zero]
          · simp [hij]
      _ = 1 := by rw [Matrix.one_mul, hUU]
  have hW1 : opNorm (NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H)) ≤ 1 :=
    opNorm_le_one_of_conjTranspose_mul_self (hunit s)
  have hW2 : opNorm (NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H)) ≤ 1 :=
    opNorm_le_one_of_conjTranspose_mul_self (hunit (-s))
  unfold heisEvol opNorm at *
  calc ‖NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H) * X *
          NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H)‖
      ≤ ‖NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H) * X‖ *
          ‖NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H)‖ := norm_mul_le _ _
    _ ≤ (‖NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H)‖ * ‖X‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) hW2 (norm_nonneg _) (by positivity)
    _ ≤ (1 * ‖X‖) * 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW1 (norm_nonneg X)) zero_le_one
    _ = ‖X‖ := by ring

lemma continuous_heisEvol {n : Type*} [Fintype n] [DecidableEq n]
    (H X : Matrix n n ℂ) : Continuous (fun s : ℝ => heisEvol H s X) := by
  unfold heisEvol
  have heq1 : (fun s : ℝ => NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H)) =
      fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)) := by
    funext s; congr 1; ext i j; simp [mul_assoc]
  have heq2 : (fun s : ℝ => NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H)) =
      fun s : ℝ => NormedSpace.exp (s • ((-Complex.I) • H)) := by
    funext s; congr 1; ext i j; simp; ring
  have hc1 : Continuous (fun s : ℝ => NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H)) := by
    rw [heq1]; exact (differentiable_exp_smul_const ℝ (Complex.I • H)).continuous
  have hc2 : Continuous (fun s : ℝ => NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H)) := by
    rw [heq2]; exact (differentiable_exp_smul_const ℝ ((-Complex.I) • H)).continuous
  exact (hc1.mul continuous_const).mul hc2

lemma integral_matrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → Matrix n n ℂ} (hF : Integrable F μ) (i j : n) :
    (∫ a, F a ∂μ) i j = ∫ a, F a i j ∂μ := by
  let L : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (L.toContinuousLinearMap.integral_comp_comm hF).symm

lemma integrable_smul_heisEvol {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (X : Matrix n n ℂ)
    {μ : Measure ℝ} {w : ℝ → ℂ} (hw : Integrable w μ) :
    Integrable (fun t : ℝ => w t • heisEvol H t X) μ := by
  refine Integrable.mono' (hw.norm.const_mul (opNorm X))
    (hw.aestronglyMeasurable.smul (continuous_heisEvol H X).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (opNorm_heisEvol_le hH t X) (norm_nonneg _)

/-- General Fourier-integral representation of `spectralMult`. -/
theorem spectralMult_eq_integral_heis {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {μ : Measure ℝ} {w : ℝ → ℂ} {f : ℝ → ℝ}
    (hw : Integrable w μ)
    (hf : ∀ ν : ℝ, ∫ t, w t * Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ)) ∂μ = (f ν : ℂ))
    (X : Matrix n n ℂ) :
    spectralMult hH f X = ∫ t, w t • heisEvol H t X ∂μ := by
  have hint := integrable_smul_heisEvol hH X hw
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let M : Matrix n n ℂ := Uᴴ * X * U
  ext i j
  rw [integral_matrix_apply hint i j]
  have hpoint : ∀ t : ℝ, (w t • heisEvol H t X) i j =
      ∑ a : n, ∑ b : n,
        (U i a * M a b * Uᴴ b j) *
          (w t * Complex.exp (Complex.I * (t : ℂ) *
            (((hH.eigenvalues a - hH.eigenvalues b : ℝ) : ℂ)))) := by
    intro t
    have hspec := heisEvol_spectral hH t X
    change (w t • heisEvol H t X) i j = _
    rw [hspec]
    change (w t • (U * (Matrix.of fun a b =>
        Complex.exp (Complex.I * (t : ℂ) *
          (((hH.eigenvalues a - hH.eigenvalues b : ℝ) : ℂ))) * M a b) * Uᴴ)) i j = _
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [hpoint]
  have hint_ab : ∀ a b : n, Integrable (fun t : ℝ =>
      (U i a * M a b * Uᴴ b j) *
        (w t * Complex.exp (Complex.I * (t : ℂ) *
          (((hH.eigenvalues a - hH.eigenvalues b : ℝ) : ℂ))))) μ := by
    intro a b
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' hw.norm
      (hw.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (t : ℂ) *
        (((hH.eigenvalues a - hH.eigenvalues b : ℝ) : ℂ))).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_ab a b]
  symm
  trans ∑ a : n, ∑ b : n,
      (U i a * M a b * Uᴴ b j) *
        ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint_ab a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, hf]
  · change _ = (U * (Matrix.of fun a b =>
        ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ) * M a b) * Uᴴ) i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring

/-! ### Algebraic properties of `spectralMult` -/

lemma spectralMult_add {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) (X Y : Matrix n n ℂ) :
    spectralMult hH f (X + Y) = spectralMult hH f X + spectralMult hH f Y := by
  unfold spectralMult
  dsimp only
  rw [Matrix.mul_add, Matrix.add_mul]
  have hof : (Matrix.of fun a b =>
      ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ) *
        (((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X * (hH.eigenvectorUnitary : Matrix n n ℂ) +
          (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Y * (hH.eigenvectorUnitary : Matrix n n ℂ)) a b)) =
      (Matrix.of fun a b => ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ) *
        ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X * (hH.eigenvectorUnitary : Matrix n n ℂ)) a b) +
      (Matrix.of fun a b => ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ) *
        ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Y * (hH.eigenvectorUnitary : Matrix n n ℂ)) a b) := by
    ext a b; simp [mul_add]
  rw [hof, Matrix.mul_add, Matrix.add_mul]

lemma spectralMult_smul {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) (c : ℂ) (X : Matrix n n ℂ) :
    spectralMult hH f (c • X) = c • spectralMult hH f X := by
  unfold spectralMult
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul]
  have hof : (Matrix.of fun a b =>
      ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ) *
        (c • ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X *
          (hH.eigenvectorUnitary : Matrix n n ℂ))) a b) =
      c • (Matrix.of fun a b => ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ) *
        ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) a b) := by
    ext a b; simp [mul_left_comm]
  rw [hof, Matrix.mul_smul, Matrix.smul_mul]

lemma spectralMult_sub {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) (X Y : Matrix n n ℂ) :
    spectralMult hH f (X - Y) = spectralMult hH f X - spectralMult hH f Y := by
  rw [sub_eq_add_neg, spectralMult_add, ← neg_one_smul ℂ Y, spectralMult_smul, neg_one_smul,
    ← sub_eq_add_neg]

lemma spectralMult_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    spectralMult hH f 1 = ((f 0 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  unfold spectralMult
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  dsimp only
  change U * (Matrix.of fun a b =>
      ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ) *
        (Uᴴ * (1 : Matrix n n ℂ) * U) a b) * Uᴴ = _
  rw [Matrix.mul_one, hUstarU]
  have hof : (Matrix.of fun a b : n =>
      ((f (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ) * (1 : Matrix n n ℂ) a b) =
      ((f 0 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [hof, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]

lemma spectralMult_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) (X : Matrix n n ℂ) :
    (spectralMult hH f X)ᴴ = spectralMult hH (fun ν => f (-ν)) Xᴴ := by
  unfold spectralMult
  dsimp only
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  have h1 : ∀ M : Matrix n n ℂ,
      (hH.eigenvectorUnitary : Matrix n n ℂ) * (M * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ) =
      (hH.eigenvectorUnitary : Matrix n n ℂ) * M * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    fun _ => (Matrix.mul_assoc _ _ _).symm
  rw [h1]
  congr 1; congr 1
  ext a b
  simp only [conjTranspose_apply, Matrix.of_apply, map_mul, Complex.star_def, Complex.conj_ofReal,
    neg_sub]
  congr 1
  change ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X *
      (hH.eigenvectorUnitary : Matrix n n ℂ))ᴴ a b = _
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma hsNorm_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUstarU : Uᴴ * U = 1) (A : Matrix n n ℂ) :
    (hsNorm (U * A * Uᴴ)) ^ 2 = (hsNorm A) ^ 2 := by
  rw [hsNorm_sq, hsNorm_sq]
  have htr : ((U * A * Uᴴ)ᴴ * (U * A * Uᴴ)).trace = (Aᴴ * A).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    calc (U * (Aᴴ * Uᴴ) * (U * A * Uᴴ)).trace
        = ((U * (Aᴴ * ((Uᴴ * U) * A))) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((U * (Aᴴ * A)) * Uᴴ).trace := by rw [hUstarU, Matrix.one_mul]
      _ = (Uᴴ * (U * (Aᴴ * A))).trace := trace_mul_comm _ _
      _ = (Aᴴ * A).trace := by rw [← Matrix.mul_assoc, hUstarU, Matrix.one_mul]
  rw [htr]

lemma hsNorm_spectralMult_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ ν, |f ν| ≤ K) (X : Matrix n n ℂ) :
    hsNorm (spectralMult hH f X) ≤ K * hsNorm X := by
  have hUstarU : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU : (hH.eigenvectorUnitary : Matrix n n ℂ) *
      (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hunit_hs' : (hsNorm ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X *
      (hH.eigenvectorUnitary : Matrix n n ℂ))) ^ 2 = (hsNorm X) ^ 2 := by
    have h := hsNorm_unitary_conj (U := (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ)
      (by simpa using hUU) X
    simpa using h
  refine (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg hK (hsNorm_nonneg _))).mp ?_
  unfold spectralMult
  dsimp only
  rw [hsNorm_unitary_conj hUstarU, mul_pow, ← hunit_hs', hsNorm_sq, hsNorm_sq,
    trace_conjTranspose_mul_self_eq_sum, trace_conjTranspose_mul_self_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf _) 2) (sq_nonneg _)

lemma continuous_matrix_of_entry {α n : Type*} [TopologicalSpace α]
    (F : α → Matrix n n ℂ) (h : ∀ a b : n, Continuous (fun u => F u a b)) :
    Continuous F :=
  continuous_pi fun a => continuous_pi fun b => h a b

/-! ### Shifted Gaussian Fourier kernel and real Gaussian integral bounds -/

noncomputable def w_gauss (μ shift t : ℝ) : ℂ :=
  (((1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (-(t ^ 2 / (4 * μ ^ 2))) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (shift : ℂ) * (t : ℂ))

lemma norm_w_gauss {μ : ℝ} (hμ : 0 < μ) (shift t : ℝ) :
    ‖w_gauss μ shift t‖ =
      (1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (-(t ^ 2 / (4 * μ ^ 2))) := by
  unfold w_gauss
  have hnn : 0 ≤ (1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (-(t ^ 2 / (4 * μ ^ 2))) :=
    mul_nonneg (div_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hμ.le))
      (Real.exp_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_exp]
  have hre : (-Complex.I * (shift : ℂ) * (t : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one]

lemma integrable_w_gauss {μ : ℝ} (hμ : 0 < μ) (shift : ℝ) :
    Integrable (w_gauss μ shift) := by
  have hb : 0 < 1 / (4 * μ ^ 2) := by positivity
  have hg : Integrable (fun t : ℝ =>
      (1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (-(1 / (4 * μ ^ 2)) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hcont : Continuous (w_gauss μ shift) := by
    unfold w_gauss
    fun_prop
  refine Integrable.mono' hg hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_w_gauss hμ]
  refine le_of_eq ?_
  congr 2; ring

theorem integral_w_gauss_fourier {μ : ℝ} (hμ : 0 < μ) (shift ν : ℝ) :
    ∫ t : ℝ, w_gauss μ shift t * Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ)) =
      ((Real.exp (-(μ ^ 2 * (ν - shift) ^ 2)) : ℝ) : ℂ) := by
  let b : ℂ := ((1 / (4 * μ ^ 2) : ℝ) : ℂ)
  have hb_re : 0 < b.re := by
    dsimp only [b]
    rw [Complex.ofReal_re]
    positivity
  have hrew : (fun t : ℝ => w_gauss μ shift t * Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ))) =
      fun t : ℝ =>
        (((1 / (2 * Real.sqrt Real.pi * μ) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (((ν - shift : ℝ) : ℂ)) * (t : ℂ)) *
            Complex.exp (-b * (t : ℂ) ^ 2)) := by
    funext t
    unfold w_gauss
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    have he1 : ((-(t ^ 2 / (4 * μ ^ 2)) : ℝ) : ℂ) = -b * (t : ℂ) ^ 2 := by
      dsimp only [b]; push_cast; ring
    have he2 : Complex.exp (-Complex.I * (shift : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ)) =
        Complex.exp (Complex.I * (((ν - shift : ℝ) : ℂ)) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he1]
    calc (((1 / (2 * Real.sqrt Real.pi * μ) : ℝ) : ℂ)) * Complex.exp (-b * (t : ℂ) ^ 2) *
          Complex.exp (-Complex.I * (shift : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ))
        = (((1 / (2 * Real.sqrt Real.pi * μ) : ℝ) : ℂ)) *
            ((Complex.exp (-Complex.I * (shift : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ))) *
              Complex.exp (-b * (t : ℂ) ^ 2)) := by ring
      _ = _ := by rw [he2]
  rw [hrew, integral_const_mul, fourierIntegral_gaussian hb_re (((ν - shift : ℝ) : ℂ))]
  have hsqrt_eq : Real.sqrt (Real.pi / (1 / (4 * μ ^ 2))) = 2 * Real.sqrt Real.pi * μ := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    have hpi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc Real.pi / (1 / (4 * μ ^ 2)) = 4 * Real.pi * μ ^ 2 := by field_simp
      _ = 4 * (Real.sqrt Real.pi) ^ 2 * μ ^ 2 := by rw [hpi]
      _ = (2 * Real.sqrt Real.pi * μ) ^ 2 := by ring
  have hcpow : (↑Real.pi / b) ^ (1 / 2 : ℂ) = (((2 * Real.sqrt Real.pi * μ) : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; ring
    have hdiv : (↑Real.pi / b) = (((Real.pi / (1 / (4 * μ ^ 2))) : ℝ) : ℂ) := by
      dsimp only [b]; rw [← Complex.ofReal_div]
    rw [hdiv, hhalf, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, hsqrt_eq]
  have hexp_eq : -((((ν - shift : ℝ) : ℂ)) ^ 2) / (4 * b) =
      ((-(μ ^ 2 * (ν - shift) ^ 2) : ℝ) : ℂ) := by
    have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    dsimp only [b]
    push_cast
    field_simp
  rw [hcpow, hexp_eq, ← mul_assoc, ← Complex.ofReal_mul]
  have hcancel : (1 / (2 * Real.sqrt Real.pi * μ)) * (2 * Real.sqrt Real.pi * μ) = 1 := by
    have hne : 2 * Real.sqrt Real.pi * μ ≠ 0 := by positivity
    exact one_div_mul_cancel hne
  rw [hcancel, Complex.ofReal_one, one_mul, Complex.ofReal_exp]

lemma gauss_lin_quad_integral_le {μ v : ℝ} (hμ : 0 < μ) :
    Integrable (fun t : ℝ =>
      (1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))) ∧
    (∫ t : ℝ, (1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))) ≤
      Real.sqrt 2 * Real.exp (2 * μ ^ 2 * v ^ 2) := by
  let g : ℝ → ℝ := fun t =>
    ((1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (2 * μ ^ 2 * v ^ 2)) *
      Real.exp (-(1 / (8 * μ ^ 2)) * t ^ 2)
  have hg_int : Integrable g :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * μ ^ 2))).const_mul _
  have hdom : ∀ t : ℝ,
      (1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2)) ≤ g t := by
    intro t
    dsimp only [g]
    rw [mul_assoc (1 / (2 * Real.sqrt Real.pi * μ)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : 0 ≤ (|t| - 4 * μ ^ 2 * v) ^ 2 / (8 * μ ^ 2) := by positivity
    have hid : 2 * μ ^ 2 * v ^ 2 + (-(1 / (8 * μ ^ 2)) * t ^ 2) -
        (v * |t| - t ^ 2 / (4 * μ ^ 2)) =
        (|t| - 4 * μ ^ 2 * v) ^ 2 / (8 * μ ^ 2) := by
      have habs : |t| ^ 2 = t ^ 2 := sq_abs t
      have hne : 8 * μ ^ 2 ≠ 0 := by positivity
      field_simp
      nlinarith [habs]
    linarith
  have hf_int : Integrable (fun t : ℝ =>
      (1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))) := by
    have hcont : Continuous (fun t : ℝ =>
        (1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))) := by
      fun_prop
    refine Integrable.mono' hg_int hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom t
  refine ⟨hf_int, ?_⟩
  calc (∫ t : ℝ, (1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2)))
      ≤ ∫ t : ℝ, g t :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hg_int
          (Filter.Eventually.of_forall hdom)
    _ = ((1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (2 * μ ^ 2 * v ^ 2)) *
          Real.sqrt (Real.pi / (1 / (8 * μ ^ 2))) := by
        dsimp only [g]
        rw [integral_const_mul, integral_gaussian (1 / (8 * μ ^ 2))]
    _ = Real.sqrt 2 * Real.exp (2 * μ ^ 2 * v ^ 2) := by
        have hsqrt : Real.sqrt (Real.pi / (1 / (8 * μ ^ 2))) =
            2 * Real.sqrt 2 * Real.sqrt Real.pi * μ := by
          refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
          rw [Real.sq_sqrt (by positivity)]
          have hpi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
          have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          calc Real.pi / (1 / (8 * μ ^ 2)) = 8 * Real.pi * μ ^ 2 := by field_simp
            _ = 4 * (Real.sqrt 2) ^ 2 * (Real.sqrt Real.pi) ^ 2 * μ ^ 2 := by rw [h2, hpi]; ring
            _ = (2 * Real.sqrt 2 * Real.sqrt Real.pi * μ) ^ 2 := by ring
        rw [hsqrt]
        have hne : 2 * Real.sqrt Real.pi * μ ≠ 0 := by positivity
        field_simp

lemma gauss_abs_mul_lin_quad_integral_le {μ v : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    Integrable (fun t : ℝ =>
      (1 / (2 * Real.sqrt Real.pi * μ)) * |t| * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))) ∧
    (∫ t : ℝ,
      (1 / (2 * Real.sqrt Real.pi * μ)) * |t| * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))) ≤
      8 * Real.exp (2 * v ^ 2) * μ := by
  let g : ℝ → ℝ := fun t =>
    ((2 / Real.sqrt Real.pi) * Real.exp (2 * v ^ 2)) *
      Real.exp (-(1 / (16 * μ ^ 2)) * t ^ 2)
  have hg_int : Integrable g :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (16 * μ ^ 2))).const_mul _
  have hdom : ∀ t : ℝ,
      (1 / (2 * Real.sqrt Real.pi * μ)) * |t| * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2)) ≤ g t := by
    intro t
    have hx : |t| / (4 * μ) ≤ Real.exp (t ^ 2 / (16 * μ ^ 2)) := by
      let x := |t| / (4 * μ)
      have hx1 : x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hx2 : x ^ 2 + 1 ≤ Real.exp (x ^ 2) := Real.add_one_le_exp (x ^ 2)
      have hx_sq : x ^ 2 = t ^ 2 / (16 * μ ^ 2) := by
        dsimp only [x]; rw [div_pow, sq_abs]; ring
      exact hx1.trans (hx_sq ▸ hx2)
    have htabs : |t| ≤ 4 * μ * Real.exp (t ^ 2 / (16 * μ ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4 * μ)
      rwa [mul_div_cancel₀ _ (by positivity : 4 * μ ≠ 0)] at this
    have hexp_le : t ^ 2 / (16 * μ ^ 2) + (v * |t| - t ^ 2 / (4 * μ ^ 2)) ≤
        2 * v ^ 2 + (-(1 / (16 * μ ^ 2)) * t ^ 2) := by
      have hμ_sq : μ ^ 2 ≤ 1 := by nlinarith
      have hdiv : t ^ 2 / 8 ≤ t ^ 2 / (8 * μ ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
      have hv_sq : v * |t| - t ^ 2 / 8 ≤ 2 * v ^ 2 := by
        have h0 : 0 ≤ (|t| - 4 * v) ^ 2 / 8 := by positivity
        have hid : 2 * v ^ 2 - (v * |t| - t ^ 2 / 8) = (|t| - 4 * v) ^ 2 / 8 := by
          have habs : |t| ^ 2 = t ^ 2 := sq_abs t
          linarith
        linarith
      have h16 : -(1 / (16 * μ ^ 2)) * t ^ 2 = -(t ^ 2 / (16 * μ ^ 2)) := by ring
      have hsplit : t ^ 2 / (4 * μ ^ 2) = t ^ 2 / (8 * μ ^ 2) + 2 * (t ^ 2 / (16 * μ ^ 2)) := by
        ring
      linarith
    calc (1 / (2 * Real.sqrt Real.pi * μ)) * |t| * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))
        ≤ (1 / (2 * Real.sqrt Real.pi * μ)) * (4 * μ * Real.exp (t ^ 2 / (16 * μ ^ 2))) *
            Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htabs (by positivity)) (Real.exp_nonneg _)
      _ = ((1 / (2 * Real.sqrt Real.pi * μ)) * (4 * μ)) *
            (Real.exp (t ^ 2 / (16 * μ ^ 2)) * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))) := by
          ring
      _ = (2 / Real.sqrt Real.pi) *
            Real.exp (t ^ 2 / (16 * μ ^ 2) + (v * |t| - t ^ 2 / (4 * μ ^ 2))) := by
          rw [← Real.exp_add]
          congr 1
          have hne : μ ≠ 0 := hμ0.ne'
          field_simp
          ring
      _ ≤ (2 / Real.sqrt Real.pi) * Real.exp (2 * v ^ 2 + (-(1 / (16 * μ ^ 2)) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = g t := by dsimp only [g]; rw [Real.exp_add]; ring
  have hf_int : Integrable (fun t : ℝ =>
      (1 / (2 * Real.sqrt Real.pi * μ)) * |t| * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))) := by
    have hcont : Continuous (fun t : ℝ =>
        (1 / (2 * Real.sqrt Real.pi * μ)) * |t| * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2))) := by
      fun_prop
    refine Integrable.mono' hg_int hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom t
  refine ⟨hf_int, ?_⟩
  calc (∫ t : ℝ, (1 / (2 * Real.sqrt Real.pi * μ)) * |t| * Real.exp (v * |t| - t ^ 2 / (4 * μ ^ 2)))
      ≤ ∫ t : ℝ, g t :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hg_int
          (Filter.Eventually.of_forall hdom)
    _ = ((2 / Real.sqrt Real.pi) * Real.exp (2 * v ^ 2)) *
          Real.sqrt (Real.pi / (1 / (16 * μ ^ 2))) := by
        dsimp only [g]
        rw [integral_const_mul, integral_gaussian (1 / (16 * μ ^ 2))]
    _ = 8 * Real.exp (2 * v ^ 2) * μ := by
        have hsqrt : Real.sqrt (Real.pi / (1 / (16 * μ ^ 2))) =
            4 * Real.sqrt Real.pi * μ := by
          refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
          rw [Real.sq_sqrt (by positivity)]
          have hpi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
          calc Real.pi / (1 / (16 * μ ^ 2)) = 16 * Real.pi * μ ^ 2 := by field_simp
            _ = 16 * (Real.sqrt Real.pi) ^ 2 * μ ^ 2 := by rw [hpi]
            _ = (4 * Real.sqrt Real.pi * μ) ^ 2 := by ring
        rw [hsqrt]
        have hne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        field_simp
        ring

/-! ### Shifted Gaussian, `gaussSmear`, `e^H gaussSmear e^{-H}`, `erfAdH`, and `expErfcAdH` shell bounds -/

noncomputable def shiftedGauss {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (μ shift : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  spectralMult hH (fun ν => Real.exp (-(μ ^ 2 * (ν - shift) ^ 2))) X

lemma gaussSmear_eq_shiftedGauss {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (μ : ℝ) (X : Matrix n n ℂ) :
    gaussSmear hH μ X = shiftedGauss hH μ 0 X := by
  unfold gaussSmear shiftedGauss
  congr 1; funext ν; rw [sub_zero]

lemma opNorm_shiftedGauss_le_hsNorm {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (μ shift : ℝ) (X : Matrix n n ℂ) :
    opNorm (shiftedGauss hH μ shift X) ≤ hsNorm X := by
  refine (opNorm_le_hsNorm _).trans ?_
  unfold shiftedGauss
  have hhs := hsNorm_spectralMult_le hH (fun ν => Real.exp (-(μ ^ 2 * (ν - shift) ^ 2)))
    zero_le_one (fun ν => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ν - shift), sq_nonneg μ])) X
  rwa [one_mul] at hhs

lemma isHermitian_finset_sum {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isHermitian_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma LocalHamiltonian.total_isHermitian {D d : ℕ} {Λ : Finset (Site D)}
    (H : LocalHamiltonian (d := d) Λ) : H.total.IsHermitian := by
  unfold LocalHamiltonian.total
  exact isHermitian_finset_sum _ _ fun k _ => H.term_herm k

theorem shiftedGauss_ball_shells {D d p R_H maxDeg m_loc : ℕ} {J_H : ℝ}
    (hd : 0 < d) (hLoc : GoILocalityInputs D d p R_H maxDeg m_loc J_H)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ C_LR v_LR : ℝ, 0 < C_LR ∧ 0 < v_LR ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        ∀ {μ : ℝ}, 0 < μ → ∀ (shift : ℝ) (x : Site D) (r₁ : ℕ)
          (O : Matrix (Config Λ d) (Config Λ d) ℂ),
          SupportedOn (Λ.filter fun y => siteDist y x ≤ r₁) O →
          HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O)
            (((2 / (1 - Real.exp (-lam))) * C_LR *
              (Real.sqrt 2 * Real.exp (2 * μ ^ 2 * v_LR ^ 2))) *
              (1 + (r₁ : ℝ)) ^ D * Real.exp (lam * (r₁ : ℝ)))
            lam (shiftedGauss H.total_isHermitian μ shift O) := by
  rcases hLoc.lr_realtime_ball lam hlam with ⟨C_LR, v_LR, hCLR, hvLR, hball⟩
  refine ⟨C_LR, v_LR, hCLR, hvLR, ?_⟩
  intro Λ H hrange hstr hdeg μ hμ shift x r₁ O hO
  have hH := H.total_isHermitian
  have hrep : shiftedGauss hH μ shift O =
      ∫ t : ℝ, w_gauss μ shift t • heisEvol H.total t O :=
    spectralMult_eq_integral_heis hH (integrable_w_gauss hμ shift)
      (integral_w_gauss_fourier hμ shift) O
  rw [hrep]
  let K : ℝ → ℝ := fun t =>
    ((1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (v_LR * |t| - t ^ 2 / (4 * μ ^ 2))) *
      (C_LR * (1 + (r₁ : ℝ)) ^ D * Real.exp (lam * (r₁ : ℝ)))
  rcases gauss_lin_quad_integral_le (v := v_LR) hμ with ⟨hg_int, hg_le⟩
  have hK_int : Integrable K := hg_int.mul_const _
  have hY_int : Integrable (fun t : ℝ => w_gauss μ shift t • heisEvol H.total t O) :=
    integrable_smul_heisEvol hH O (integrable_w_gauss hμ shift)
  have hY_sh : ∀ t : ℝ,
      HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O) (K t) lam
        (w_gauss μ shift t • heisEvol H.total t O) := by
    intro t
    have hb := hball H hrange hstr hdeg x r₁ O t hO
    have hsm := hb.smul (fun _ => norm_nonneg O) (by positivity) (w_gauss μ shift t)
      (le_of_eq (norm_w_gauss hμ shift t))
    have hkeq : ((1 / (2 * Real.sqrt Real.pi * μ)) * Real.exp (-(t ^ 2 / (4 * μ ^ 2)))) *
        (C_LR * (1 + (r₁ : ℝ)) ^ D * Real.exp (v_LR * |t| + lam * (r₁ : ℝ))) = K t := by
      dsimp only [K]
      rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]
      ring
    rwa [hkeq] at hsm
  have hint_sh := hasShellWeights_integral_ball hd volume x (norm_nonneg O) hlam _ K hY_int hK_int
    (Filter.Eventually.of_forall fun t => by dsimp only [K]; positivity)
    (Filter.Eventually.of_forall hY_sh)
  refine hint_sh.mono_const (fun _ => norm_nonneg O) ?_
  have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hK_eq : (∫ t : ℝ, K t) =
      (∫ t : ℝ, (1 / (2 * Real.sqrt Real.pi * μ)) *
        Real.exp (v_LR * |t| - t ^ 2 / (4 * μ ^ 2))) *
      (C_LR * (1 + (r₁ : ℝ)) ^ D * Real.exp (lam * (r₁ : ℝ))) := integral_mul_const _ _
  rw [hK_eq]
  calc (2 / (1 - Real.exp (-lam))) *
        ((∫ t : ℝ, (1 / (2 * Real.sqrt Real.pi * μ)) *
          Real.exp (v_LR * |t| - t ^ 2 / (4 * μ ^ 2))) *
          (C_LR * (1 + (r₁ : ℝ)) ^ D * Real.exp (lam * (r₁ : ℝ))))
      ≤ (2 / (1 - Real.exp (-lam))) *
          ((Real.sqrt 2 * Real.exp (2 * μ ^ 2 * v_LR ^ 2)) *
            (C_LR * (1 + (r₁ : ℝ)) ^ D * Real.exp (lam * (r₁ : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg_le (by positivity)) (by positivity)
    _ = ((2 / (1 - Real.exp (-lam))) * C_LR *
          (Real.sqrt 2 * Real.exp (2 * μ ^ 2 * v_LR ^ 2))) *
          (1 + (r₁ : ℝ)) ^ D * Real.exp (lam * (r₁ : ℝ)) := by ring

/-- Uniform `HasAllShellWeights` preservation for `gaussSmear` across all `0 < μ ≤ 1`. -/
theorem gaussSmear_allShells_unif {D d p R_H maxDeg m_loc : ℕ} {J_H : ℝ}
    (hd : 0 < d) (hLoc : GoILocalityInputs D d p R_H maxDeg m_loc J_H)
    (inProf : ℝ → ℝ) (hin : ∀ lam, 0 < lam → 0 < inProf lam) :
    ∃ outProf : ℝ → ℝ, (∀ lam, 0 < lam → 0 < outProf lam) ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        ∀ {J : Type*} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
          (∀ j, 0 ≤ weights j) →
          ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 →
          ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
            HasAllShellWeights centers weights inProf X →
            HasAllShellWeights centers weights outProf
              (gaussSmear H.total_isHermitian μ X) := by
  classical
  have h1e : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let outProf : ℝ → ℝ := fun lam =>
    if hlam : 0 < lam then
      let C_LR := Classical.choose (shiftedGauss_ball_shells hd hLoc lam hlam)
      let v_LR := Classical.choose (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      (((2 / (1 - Real.exp (-lam))) * C_LR * (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2))) *
        (2 * (D : ℝ) + 1) ^ D) *
        (1 / (1 - Real.exp (-(1 / 2 : ℝ)))) * inProf (lam + 1)
    else 1
  refine ⟨outProf, ?_, ?_⟩
  · intro lam hlam
    dsimp only [outProf]
    split_ifs
    have hspec := Classical.choose_spec (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
    rcases hspec with ⟨hCLR, _hvLR, _⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hin1 : 0 < inProf (lam + 1) := hin _ (by linarith)
    positivity
  · intro Λ H hrange hstr hdeg J _ centers weights hw μ hμ0 hμ1 X hX lam hlam
    dsimp only [outProf]
    split_ifs
    let C_LR := Classical.choose (shiftedGauss_ball_shells hd hLoc lam hlam)
    let v_LR := Classical.choose (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
    rcases Classical.choose_spec (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      with ⟨hCLR, hvLR, hball⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    let C_Φ := (2 / (1 - Real.exp (-lam))) * C_LR * (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2))
    let Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
      { toFun := gaussSmear H.total_isHermitian μ
        map_add' := spectralMult_add _ _
        map_smul' := spectralMult_smul _ _ }
    have hres := flatten_linear_ball_poly_to_shells (C_Φ := C_Φ) (δ := 0) Φ centers weights hw
      (by dsimp only [C_Φ]; positivity) hlam le_rfl
      (by rw [add_zero]; exact (hin _ (by linarith)).le) hX
      fun x r₁ O hO => by
        change HasShellWeights _ _ _ _ (gaussSmear H.total_isHermitian μ O)
        rw [gaussSmear_eq_shiftedGauss]
        refine (hball H hrange hstr hdeg hμ0 0 x r₁ O hO).mono_const (fun _ => norm_nonneg O) ?_
        rw [add_zero]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (Real.exp_nonneg _)
        dsimp only [C_Φ]
        have hμ_sq : 2 * μ ^ 2 * v_LR ^ 2 ≤ 2 * v_LR ^ 2 := by
          have : μ ^ 2 ≤ 1 := by nlinarith
          nlinarith
        gcongr
    rw [add_zero] at hres
    exact hres

lemma exp_conj_gaussSmear_eq_shiftedGauss {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {μ : ℝ} (hμ : 0 < μ) (X : Matrix n n ℂ) :
    NormedSpace.exp H * gaussSmear hH μ X * NormedSpace.exp (-H) =
      ((Real.exp (1 / (4 * μ ^ 2)) : ℝ) : ℂ) • shiftedGauss hH μ (1 / (2 * μ ^ 2)) X := by
  have h1 : H = (((1 : ℝ) : ℂ) • H) := by simp
  have h2 : -H = (((-1 : ℝ) : ℂ) • H) := by simp
  conv_lhs =>
    arg 1; arg 1; rw [h1, exp_real_smul_spectral_pub hH 1]
  conv_lhs =>
    arg 2; rw [h2, exp_real_smul_spectral_pub hH (-1)]
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let d₁ : n → ℂ := fun i => ((Real.exp (1 * hH.eigenvalues i) : ℝ) : ℂ)
  let d₂ : n → ℂ := fun i => ((Real.exp (-1 * hH.eigenvalues i) : ℝ) : ℂ)
  unfold gaussSmear shiftedGauss spectralMult
  dsimp only
  change (U * diagonal d₁ * Uᴴ) *
      (U * (Matrix.of fun a b =>
        ((Real.exp (-(μ ^ 2 * (hH.eigenvalues a - hH.eigenvalues b) ^ 2)) : ℝ) : ℂ) *
          (Uᴴ * X * U) a b) * Uᴴ) *
      (U * diagonal d₂ * Uᴴ) = _
  have hsimp : ∀ M : Matrix n n ℂ,
      (U * diagonal d₁ * Uᴴ) * (U * M * Uᴴ) * (U * diagonal d₂ * Uᴴ) =
        U * (diagonal d₁ * M * diagonal d₂) * Uᴴ := by
    intro M
    calc (U * diagonal d₁ * Uᴴ) * (U * M * Uᴴ) * (U * diagonal d₂ * Uᴴ)
        = U * (diagonal d₁ * ((Uᴴ * U) * M * ((Uᴴ * U) * diagonal d₂))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal d₁ * M * diagonal d₂) * Uᴴ := by
          rw [hUstarU, Matrix.one_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [hsimp]
  have hsmul : ∀ (c : ℂ) (A B C : Matrix n n ℂ), c • (A * B * C) = A * (c • B) * C :=
    fun _ _ _ _ => by simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul]
  congr 1; congr 1
  ext a b
  simp only [diagonal_mul, mul_diagonal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, d₁, d₂]
  have hexp : Real.exp (1 * hH.eigenvalues a) *
      Real.exp (-(μ ^ 2 * (hH.eigenvalues a - hH.eigenvalues b) ^ 2)) *
      Real.exp (-1 * hH.eigenvalues b) =
      Real.exp (1 / (4 * μ ^ 2)) *
        Real.exp (-(μ ^ 2 * ((hH.eigenvalues a - hH.eigenvalues b) - 1 / (2 * μ ^ 2)) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hne : μ ≠ 0 := hμ.ne'
    field_simp
    ring
  calc ((Real.exp (1 * hH.eigenvalues a) : ℝ) : ℂ) *
        (((Real.exp (-(μ ^ 2 * (hH.eigenvalues a - hH.eigenvalues b) ^ 2)) : ℝ) : ℂ) *
          (Uᴴ * X * U) a b) *
        ((Real.exp (-1 * hH.eigenvalues b) : ℝ) : ℂ)
      = ((Real.exp (1 * hH.eigenvalues a) *
          Real.exp (-(μ ^ 2 * (hH.eigenvalues a - hH.eigenvalues b) ^ 2)) *
          Real.exp (-1 * hH.eigenvalues b) : ℝ) : ℂ) * (Uᴴ * X * U) a b := by
        push_cast; ring
    _ = _ := by rw [hexp]; push_cast; ring

/-- `e^H * gaussSmear hH μ X * e^{-H}` preserves `HasAllShellWeights` for any fixed `μ > 0`. -/
theorem exp_conj_gaussSmear_allShells {D d p R_H maxDeg m_loc : ℕ} {J_H : ℝ}
    (hd : 0 < d) (hLoc : GoILocalityInputs D d p R_H maxDeg m_loc J_H)
    (μ : ℝ) (hμ : 0 < μ)
    (inProf : ℝ → ℝ) (hin : ∀ lam, 0 < lam → 0 < inProf lam) :
    ∃ outProf : ℝ → ℝ, (∀ lam, 0 < lam → 0 < outProf lam) ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        ∀ {J : Type*} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
          (∀ j, 0 ≤ weights j) →
          ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
            HasAllShellWeights centers weights inProf X →
            HasAllShellWeights centers weights outProf
              (NormedSpace.exp H.total * gaussSmear H.total_isHermitian μ X *
                NormedSpace.exp (-H.total)) := by
  classical
  have h1e : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let outProf : ℝ → ℝ := fun lam =>
    if hlam : 0 < lam then
      let C_LR := Classical.choose (shiftedGauss_ball_shells hd hLoc lam hlam)
      let v_LR := Classical.choose (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      Real.exp (1 / (4 * μ ^ 2)) *
        ((((2 / (1 - Real.exp (-lam))) * C_LR * (Real.sqrt 2 * Real.exp (2 * μ ^ 2 * v_LR ^ 2))) *
          (2 * (D : ℝ) + 1) ^ D) *
          (1 / (1 - Real.exp (-(1 / 2 : ℝ)))) * inProf (lam + 1))
    else 1
  refine ⟨outProf, ?_, ?_⟩
  · intro lam hlam
    dsimp only [outProf]
    split_ifs
    rcases Classical.choose_spec (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      with ⟨hCLR, _hvLR, _⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hin1 : 0 < inProf (lam + 1) := hin _ (by linarith)
    positivity
  · intro Λ H hrange hstr hdeg J _ centers weights hw X hX lam hlam
    dsimp only [outProf]
    split_ifs
    let C_LR := Classical.choose (shiftedGauss_ball_shells hd hLoc lam hlam)
    let v_LR := Classical.choose (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
    rcases Classical.choose_spec (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      with ⟨hCLR, hvLR, hball⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    let C_Φ := (2 / (1 - Real.exp (-lam))) * C_LR * (Real.sqrt 2 * Real.exp (2 * μ ^ 2 * v_LR ^ 2))
    let Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
      { toFun := shiftedGauss H.total_isHermitian μ (1 / (2 * μ ^ 2))
        map_add' := spectralMult_add _ _
        map_smul' := spectralMult_smul _ _ }
    have hres := flatten_linear_ball_poly_to_shells (C_Φ := C_Φ) (δ := 0) Φ centers weights hw
      (by dsimp only [C_Φ]; positivity) hlam le_rfl
      (by rw [add_zero]; exact (hin _ (by linarith)).le) hX
      fun x r₁ O hO => by
        rw [add_zero]
        exact hball H hrange hstr hdeg hμ (1 / (2 * μ ^ 2)) x r₁ O hO
    rw [exp_conj_gaussSmear_eq_shiftedGauss H.total_isHermitian hμ X]
    rw [add_zero] at hres
    refine hres.smul hw
      (by have := hin (lam + 1) (by linarith); dsimp only [C_Φ]; positivity)
      (K := Real.exp (1 / (4 * μ ^ 2)))
      ((Real.exp (1 / (4 * μ ^ 2)) : ℝ) : ℂ) ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

lemma hasDerivAt_heisEvol {n : Type*} [Fintype n] [DecidableEq n]
    (H O : Matrix n n ℂ) (u : ℝ) :
    HasDerivAt (fun s : ℝ => heisEvol H s O)
      (Complex.I • heisEvol H u (H * O - O * H)) u := by
  have heq1 : (fun s : ℝ => NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H)) =
      fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)) := by
    funext s; congr 1; ext i j; simp [mul_assoc]
  have heq2 : (fun s : ℝ => NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H)) =
      fun s : ℝ => NormedSpace.exp (s • ((-Complex.I) • H)) := by
    funext s; congr 1; ext i j; simp; ring
  have heq1' : (fun s : ℝ => NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H) * O) =
      fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)) * O :=
    funext fun s => congrArg (· * O) (congrFun heq1 s)
  have hd1 : HasDerivAt (fun s : ℝ =>
      NormedSpace.exp ((((s : ℝ) : ℂ) * Complex.I) • H) * O)
      ((NormedSpace.exp ((((u : ℝ) : ℂ) * Complex.I) • H) * (Complex.I • H)) * O) u := by
    rw [heq1', congrFun heq1 u]
    exact (hasDerivAt_exp_smul_const (Complex.I • H) u).mul_const O
  have hd2 : HasDerivAt (fun s : ℝ =>
      NormedSpace.exp ((((-s : ℝ) : ℂ) * Complex.I) • H))
      (((-Complex.I) • H) * NormedSpace.exp ((((-u : ℝ) : ℂ) * Complex.I) • H)) u := by
    rw [heq2, congrFun heq2 u]
    exact hasDerivAt_exp_smul_const' ((-Complex.I) • H) u
  refine (hd1.fun_mul hd2).congr_deriv ?_
  unfold heisEvol
  rw [neg_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
  abel

lemma heisEvol_sub_self_eq_intervalIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (H O : Matrix n n ℂ) (t : ℝ) :
    heisEvol H t O - O =
      ∫ u in (0 : ℝ)..t, Complex.I • heisEvol H u (H * O - O * H) := by
  have h0 : heisEvol H 0 O = O := by
    unfold heisEvol; simp
  have hcont : Continuous (fun u : ℝ => Complex.I • heisEvol H u (H * O - O * H)) :=
    (continuous_heisEvol H (H * O - O * H)).const_smul Complex.I
  ext i j
  let L : Matrix n n ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcomm : (∫ u in (0 : ℝ)..t, Complex.I • heisEvol H u (H * O - O * H)) i j =
      ∫ u in (0 : ℝ)..t, L (Complex.I • heisEvol H u (H * O - O * H)) :=
    (L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t)).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u _ => L.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_heisEvol H O u))
    ((L.continuous.comp hcont).intervalIntegrable 0 t)
  change (∫ u in (0 : ℝ)..t, L (Complex.I • heisEvol H u (H * O - O * H))) =
    (heisEvol H t O) i j - (heisEvol H 0 O) i j at hftc
  rw [h0] at hftc
  rw [hcomm, Matrix.sub_apply, hftc]

/-- Uniform `O(μ)` shell-weight bound for `gaussSmear hH μ X - X` across all `0 < μ ≤ 1`. -/
theorem gaussSmear_sub_self_allShells {D d p R_H maxDeg m_loc : ℕ} {J_H : ℝ}
    (hd : 0 < d) (hJH : 0 ≤ J_H) (hLoc : GoILocalityInputs D d p R_H maxDeg m_loc J_H)
    (inProf : ℝ → ℝ) (hin : ∀ lam, 0 < lam → 0 < inProf lam) :
    ∃ outProf : ℝ → ℝ, (∀ lam, 0 < lam → 0 < outProf lam) ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        ∀ {J : Type*} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
          (∀ j, 0 ≤ weights j) →
          ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 →
          ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
            HasAllShellWeights centers weights inProf X →
            HasAllShellWeights centers weights outProf
              (((μ⁻¹ : ℝ) : ℂ) • (gaussSmear H.total_isHermitian μ X - X)) := by
  classical
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let C_poly : ℝ := (2 * (D : ℝ) + 1) ^ D
  let C_comm : ℝ := 2 * (J_H + 1) * ((maxDeg : ℝ) + 1) * (2 * (D : ℝ) + 1) ^ D
  let outProf : ℝ → ℝ := fun lam =>
    if hlam : 0 < lam then
      let C_LR := Classical.choose (hLoc.lr_realtime_ball lam hlam)
      let v_LR := Classical.choose (Classical.choose_spec (hLoc.lr_realtime_ball lam hlam))
      ((2 / (1 - Real.exp (-lam))) ^ 2 * C_LR * C_poly * C_comm *
        Real.exp ((lam + 1) * (R_H : ℝ)) * (8 * Real.exp (2 * v_LR ^ 2))) *
        (1 / (1 - Real.exp (-1))) * inProf (lam + 3)
    else 1
  refine ⟨outProf, ?_, ?_⟩
  · intro lam hlam
    dsimp only [outProf]
    split_ifs
    rcases Classical.choose_spec (Classical.choose_spec (hLoc.lr_realtime_ball lam hlam))
      with ⟨hCLR, _hvLR, _⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hin3 : 0 < inProf (lam + 3) := hin _ (by linarith)
    dsimp only [C_poly, C_comm]; positivity
  · intro Λ H hrange hstr hdeg J _ centers weights hw μ hμ0 hμ1 X hX lam hlam
    dsimp only [outProf]
    split_ifs
    let C_LR := Classical.choose (hLoc.lr_realtime_ball lam hlam)
    let v_LR := Classical.choose (Classical.choose_spec (hLoc.lr_realtime_ball lam hlam))
    rcases Classical.choose_spec (Classical.choose_spec (hLoc.lr_realtime_ball lam hlam))
      with ⟨hCLR, hvLR, hball⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hH := H.total_isHermitian
    let C_step := (2 / (1 - Real.exp (-lam))) * C_LR * C_poly * C_comm *
      Real.exp ((lam + 1) * (R_H : ℝ))
    let C_Φ := (2 / (1 - Real.exp (-lam))) * C_step * (8 * Real.exp (2 * v_LR ^ 2))
    have hball_heis_diff : ∀ (x : Site D) (r₁ : ℕ) (O : Matrix (Config Λ d) (Config Λ d) ℂ),
        SupportedOn (Λ.filter fun y => siteDist y x ≤ r₁) O →
        ∀ t : ℝ,
          HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O)
            (C_step * |t| * Real.exp (v_LR * |t|) * Real.exp ((lam + 2) * (r₁ : ℝ)))
            lam (heisEvol H.total t O - O) := by
      intro x r₁ O hO t
      let O' := H.total * O - O * H.total
      rcases comm_localHamiltonian_ball hJH H hrange hstr hdeg x r₁ O hO with ⟨hO'_supp, hO'_norm⟩
      have hO'_le : opNorm O' ≤ C_comm * Real.exp (r₁ : ℝ) * opNorm O := by
        have hpoly := poly_ball_mul_exp_neg_le D r₁
        have hpoly' : ((2 * r₁ + 1 : ℝ) ^ D) ≤ (2 * (D : ℝ) + 1) ^ D * Real.exp (r₁ : ℝ) := by
          calc ((2 * r₁ + 1 : ℝ) ^ D)
              = (((2 * r₁ + 1 : ℝ) ^ D) * Real.exp (-(r₁ : ℝ))) * Real.exp (r₁ : ℝ) := by
                rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            _ ≤ (2 * (D : ℝ) + 1) ^ D * Real.exp (r₁ : ℝ) :=
                mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
        refine hO'_norm.trans ?_
        dsimp only [C_comm]
        have hJ1 : J_H ≤ J_H + 1 := by linarith
        have hm1 : (maxDeg : ℝ) ≤ (maxDeg : ℝ) + 1 := by linarith
        have hOnn : 0 ≤ opNorm O := norm_nonneg O
        calc 2 * J_H * (maxDeg : ℝ) * ((2 * r₁ + 1 : ℝ) ^ D) * opNorm O
            ≤ 2 * (J_H + 1) * ((maxDeg : ℝ) + 1) *
                ((2 * (D : ℝ) + 1) ^ D * Real.exp (r₁ : ℝ)) * opNorm O := by gcongr
          _ = 2 * (J_H + 1) * ((maxDeg : ℝ) + 1) * (2 * (D : ℝ) + 1) ^ D *
                Real.exp (r₁ : ℝ) * opNorm O := by ring
      have hpoint_sh : ∀ u : ℝ, |u| ≤ |t| →
          HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O)
            (C_LR * C_poly * C_comm * Real.exp ((lam + 1) * (R_H : ℝ)) * Real.exp (v_LR * |t|) *
              Real.exp ((lam + 2) * (r₁ : ℝ)))
            lam (Complex.I • heisEvol H.total u O') := by
        intro u hu
        have hb := hball H hrange hstr hdeg x (r₁ + R_H) O' u hO'_supp
        have hb' := hb.mono_weight (by positivity) fun _ => hO'_le
        have hb'' := hb'.smul (fun _ => norm_nonneg O) (by dsimp only [C_comm]; positivity)
          (K := 1) Complex.I (by simp)
        refine hb''.mono_const (fun _ => norm_nonneg O) ?_
        rw [one_mul]
        have hpoly_r := poly_one_add_le_mul_exp D (r₁ + R_H)
        rw [Nat.cast_add] at hpoly_r ⊢
        have hexp_u : Real.exp ((r₁ : ℝ) + (R_H : ℝ)) *
              Real.exp (v_LR * |u| + lam * ((r₁ : ℝ) + (R_H : ℝ))) * Real.exp (r₁ : ℝ) ≤
            Real.exp ((lam + 1) * (R_H : ℝ)) * Real.exp (v_LR * |t|) *
              Real.exp ((lam + 2) * (r₁ : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : v_LR * |u| ≤ v_LR * |t| := mul_le_mul_of_nonneg_left hu hvLR.le
          linarith
        calc C_LR * (1 + ((r₁ : ℝ) + (R_H : ℝ))) ^ D *
              Real.exp (v_LR * |u| + lam * ((r₁ : ℝ) + (R_H : ℝ))) *
              (C_comm * Real.exp (r₁ : ℝ))
            ≤ C_LR * (C_poly * Real.exp ((r₁ : ℝ) + (R_H : ℝ))) *
              Real.exp (v_LR * |u| + lam * ((r₁ : ℝ) + (R_H : ℝ))) *
              (C_comm * Real.exp (r₁ : ℝ)) := by
              dsimp only [C_poly]
              have hC_nn : 0 ≤ C_comm := by dsimp only [C_comm]; positivity
              gcongr
          _ = (C_LR * C_poly * C_comm) *
                (Real.exp ((r₁ : ℝ) + (R_H : ℝ)) *
                  Real.exp (v_LR * |u| + lam * ((r₁ : ℝ) + (R_H : ℝ))) * Real.exp (r₁ : ℝ)) := by
              ring
          _ ≤ (C_LR * C_poly * C_comm) *
                (Real.exp ((lam + 1) * (R_H : ℝ)) * Real.exp (v_LR * |t|) *
                  Real.exp ((lam + 2) * (r₁ : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_u (by dsimp only [C_poly, C_comm]; positivity)
          _ = _ := by ring
      rw [heisEvol_sub_self_eq_intervalIntegral H.total O t]
      let Ku : ℝ := C_LR * C_poly * C_comm * Real.exp ((lam + 1) * (R_H : ℝ)) *
        Real.exp (v_LR * |t|) * Real.exp ((lam + 2) * (r₁ : ℝ))
      have hKu_nn : 0 ≤ Ku := by dsimp only [Ku, C_poly, C_comm]; positivity
      have hF_cont : Continuous (fun u : ℝ => Complex.I • heisEvol H.total u O') :=
        (continuous_heisEvol H.total O').const_smul Complex.I
      rcases le_total 0 t with ht | ht
      · rw [intervalIntegral.integral_of_le ht]
        have hY_int : Integrable (fun u : ℝ => Complex.I • heisEvol H.total u O')
            (volume.restrict (Set.Ioc 0 t)) := hF_cont.integrableOn_Ioc
        have hK_int : Integrable (fun _ : ℝ => Ku) (volume.restrict (Set.Ioc 0 t)) :=
          integrableOn_const (hs := by simp)
        have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 t)),
            HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O) Ku lam
              (Complex.I • heisEvol H.total u O') := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hpoint_sh u (by rw [abs_of_pos hu.1, abs_of_nonneg ht]; exact hu.2)
        have hsh := hasShellWeights_integral_ball hd (volume.restrict (Set.Ioc 0 t)) x
          (norm_nonneg O) hlam _ (fun _ => Ku) hY_int hK_int
          (Filter.Eventually.of_forall fun _ => hKu_nn) hae
        have hint_K : (∫ _ : ℝ in Set.Ioc 0 t, Ku) = |t| * Ku := by
          rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const, sub_zero,
            smul_eq_mul, abs_of_nonneg ht]
        rw [hint_K] at hsh
        refine hsh.mono_const (fun _ => norm_nonneg O) (le_of_eq ?_)
        dsimp only [C_step, Ku]; ring
      · rw [intervalIntegral.integral_of_ge ht]
        have hY_int : Integrable (fun u : ℝ => Complex.I • heisEvol H.total u O')
            (volume.restrict (Set.Ioc t 0)) := hF_cont.integrableOn_Ioc
        have hK_int : Integrable (fun _ : ℝ => Ku) (volume.restrict (Set.Ioc t 0)) :=
          integrableOn_const (hs := by simp)
        have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc t 0)),
            HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O) Ku lam
              (Complex.I • heisEvol H.total u O') := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hpoint_sh u (by
            rw [abs_of_nonpos hu.2, abs_of_nonpos ht]
            linarith [hu.1])
        have hsh := hasShellWeights_integral_ball hd (volume.restrict (Set.Ioc t 0)) x
          (norm_nonneg O) hlam _ (fun _ => Ku) hY_int hK_int
          (Filter.Eventually.of_forall fun _ => hKu_nn) hae
        have hint_K : (∫ _ : ℝ in Set.Ioc t 0, Ku) = |t| * Ku := by
          rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const, zero_sub,
            smul_eq_mul, abs_of_nonpos ht]
        rw [hint_K] at hsh
        have hneg_sh : HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O)
            (1 * ((2 / (1 - Real.exp (-lam))) * (|t| * Ku))) lam
            (- ∫ u : ℝ in Set.Ioc t 0, Complex.I • heisEvol H.total u O') := by
          have hs := hsh.smul (fun _ => norm_nonneg O) (by positivity) (K := 1) (-1 : ℂ) (by simp)
          rwa [neg_one_smul] at hs
        refine hneg_sh.mono_const (fun _ => norm_nonneg O) (le_of_eq ?_)
        dsimp only [C_step, Ku]; ring
    let Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
      { toFun := fun M => (((μ⁻¹ : ℝ) : ℂ) • (gaussSmear hH μ M - M))
        map_add' := fun M₁ M₂ => by
          unfold gaussSmear
          rw [spectralMult_add]
          simp [smul_sub, smul_add]; abel
        map_smul' := fun c M => by
          unfold gaussSmear
          simp only [RingHom.id_apply]
          rw [spectralMult_smul, smul_sub, smul_sub, smul_comm (((μ⁻¹ : ℝ) : ℂ)) c,
            smul_comm (((μ⁻¹ : ℝ) : ℂ)) c, ← smul_sub] }
    have hlam3 : lam + 2 + 1 = lam + 3 := by ring
    have hres := flatten_linear_ball_to_shells (C_Φ := C_Φ) (δ := 2) Φ centers weights hw
      (by dsimp only [C_Φ, C_step, C_poly, C_comm]; positivity) hlam (by norm_num)
      (by rw [hlam3]; exact (hin _ (by linarith)).le) hX fun x r₁ O hO => by
        change HasShellWeights _ _ _ _ (((μ⁻¹ : ℝ) : ℂ) • (gaussSmear hH μ O - O))
        have hw0_int := integrable_w_gauss hμ0 0
        have hw0_one : ∫ t : ℝ, w_gauss μ 0 t = 1 := by
          have h := integral_w_gauss_fourier hμ0 0 0
          simpa using h
        have hdiff_int_eq : gaussSmear hH μ O - O =
            ∫ t : ℝ, w_gauss μ 0 t • (heisEvol H.total t O - O) := by
          rw [gaussSmear_eq_shiftedGauss]
          unfold shiftedGauss
          rw [spectralMult_eq_integral_heis hH hw0_int (integral_w_gauss_fourier hμ0 0) O]
          have hO_int : O = ∫ t : ℝ, w_gauss μ 0 t • O := by
            rw [integral_smul_const, hw0_one, one_smul]
          conv_lhs => arg 2; rw [hO_int]
          rw [← integral_sub (integrable_smul_heisEvol hH O hw0_int) (hw0_int.smul_const O)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun t => (smul_sub _ _ _).symm)
        have hsmul_int_eq : (((μ⁻¹ : ℝ) : ℂ) • (gaussSmear hH μ O - O)) =
            ∫ t : ℝ, (((μ⁻¹ : ℝ) : ℂ) • (w_gauss μ 0 t • (heisEvol H.total t O - O))) := by
          rw [hdiff_int_eq, ← integral_smul]
        rw [hsmul_int_eq]
        rcases gauss_abs_mul_lin_quad_integral_le (v := v_LR) hμ0 hμ1 with ⟨hg_int, hg_le⟩
        let Kt : ℝ → ℝ := fun t =>
          μ⁻¹ * (((1 / (2 * Real.sqrt Real.pi * μ)) * |t| *
            Real.exp (v_LR * |t| - t ^ 2 / (4 * μ ^ 2))) *
            (C_step * Real.exp ((lam + 2) * (r₁ : ℝ))))
        have hKt_int : Integrable Kt := (hg_int.mul_const _).const_mul _
        have hYt_int : Integrable (fun t : ℝ =>
            (((μ⁻¹ : ℝ) : ℂ) • (w_gauss μ 0 t • (heisEvol H.total t O - O)))) :=
          Integrable.smul (((μ⁻¹ : ℝ) : ℂ))
            (((integrable_smul_heisEvol hH O hw0_int).sub (hw0_int.smul_const O)).congr
              (Filter.Eventually.of_forall fun t => (smul_sub _ _ _).symm))
        have hYt_sh : ∀ t : ℝ,
            HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O) (Kt t) lam
              (((μ⁻¹ : ℝ) : ℂ) • (w_gauss μ 0 t • (heisEvol H.total t O - O))) := by
          intro t
          have hs1 := (hball_heis_diff x r₁ O hO t).smul (fun _ => norm_nonneg O)
            (by dsimp only [C_step, C_poly, C_comm]; positivity) (w_gauss μ 0 t)
            (le_of_eq (norm_w_gauss hμ0 0 t))
          have hs2 := hs1.smul (fun _ => norm_nonneg O)
            (by dsimp only [C_step, C_poly, C_comm]; positivity) (K := μ⁻¹) (((μ⁻¹ : ℝ) : ℂ))
            (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
          refine hs2.mono_const (fun _ => norm_nonneg O) (le_of_eq ?_)
          dsimp only [Kt]
          rw [sub_eq_add_neg, Real.exp_add]
          ring
        have hsh := hasShellWeights_integral_ball hd volume x (norm_nonneg O) hlam _ Kt
          hYt_int hKt_int
          (Filter.Eventually.of_forall fun t => by dsimp only [Kt, C_step, C_poly, C_comm]; positivity)
          (Filter.Eventually.of_forall hYt_sh)
        refine hsh.mono_const (fun _ => norm_nonneg O) ?_
        have hKt_int_eq : (∫ t : ℝ, Kt t) =
            μ⁻¹ * ((∫ t : ℝ, (1 / (2 * Real.sqrt Real.pi * μ)) * |t| *
              Real.exp (v_LR * |t| - t ^ 2 / (4 * μ ^ 2))) *
              (C_step * Real.exp ((lam + 2) * (r₁ : ℝ)))) := by
          dsimp only [Kt]
          rw [integral_const_mul, integral_mul_const]
        rw [hKt_int_eq]
        calc (2 / (1 - Real.exp (-lam))) *
              (μ⁻¹ * ((∫ t : ℝ, (1 / (2 * Real.sqrt Real.pi * μ)) * |t| *
                Real.exp (v_LR * |t| - t ^ 2 / (4 * μ ^ 2))) *
                (C_step * Real.exp ((lam + 2) * (r₁ : ℝ)))))
            ≤ (2 / (1 - Real.exp (-lam))) *
                (μ⁻¹ * ((8 * Real.exp (2 * v_LR ^ 2) * μ) *
                  (C_step * Real.exp ((lam + 2) * (r₁ : ℝ))))) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hg_le (by dsimp only [C_step, C_poly, C_comm]; positivity))
                  (by positivity))
                (by positivity)
          _ = C_Φ * Real.exp ((lam + 2) * (r₁ : ℝ)) := by
              dsimp only [C_Φ]
              have hne : μ ≠ 0 := hμ0.ne'
              field_simp
    rw [hlam3] at hres
    have hCeq : C_Φ * (1 / (1 - Real.exp (-1))) * inProf (lam + 3) =
        ((2 / (1 - Real.exp (-lam))) ^ 2 * C_LR * C_poly * C_comm *
          Real.exp ((lam + 1) * (R_H : ℝ)) * (8 * Real.exp (2 * v_LR ^ 2))) *
          (1 / (1 - Real.exp (-1))) * inProf (lam + 3) := by
      dsimp only [C_Φ, C_step]; ring
    rwa [hCeq] at hres

/-! ### `realErf`, `realErfc`, `erfAdH`, and `expErfcAdH` representations and shell bounds -/

lemma realErf_zero : realErf 0 = 0 := by
  unfold realErf
  rw [intervalIntegral.integral_same, mul_zero]

lemma realErfc_zero : realErfc 0 = 1 := by
  unfold realErfc
  rw [realErf_zero, sub_zero]

lemma realErf_neg (x : ℝ) : realErf (-x) = -realErf x := by
  unfold realErf
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (fun t : ℝ => Real.exp (-(t ^ 2)))
  simp only [even_two.neg_pow, neg_zero] at hcomp
  rw [intervalIntegral.integral_symm 0 (-x)] at hcomp
  rw [hcomp]; ring

lemma erfAdH_one_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (σ : ℝ) :
    erfAdH hH σ 1 = 0 := by
  unfold erfAdH
  rw [spectralMult_one, mul_zero, realErf_zero, Complex.ofReal_zero, zero_smul]

lemma expErfcAdH_one_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (σ : ℝ) :
    expErfcAdH hH σ 1 = 1 := by
  unfold expErfcAdH
  rw [spectralMult_one, zero_div, Real.exp_zero, mul_zero, realErfc_zero, mul_one,
    Complex.ofReal_one, one_smul]

lemma hermPart_erfAdH_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (σ : ℝ)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    hermPart (erfAdH hH σ X) = 0 := by
  unfold hermPart erfAdH
  rw [spectralMult_conjTranspose, hX.eq]
  have hneg : (spectralMult hH (fun ν => realErf (σ * -ν)) X) =
      -spectralMult hH (fun ν => realErf (σ * ν)) X := by
    unfold spectralMult
    dsimp only
    rw [← Matrix.neg_mul, ← Matrix.mul_neg]
    congr 1; congr 1
    ext a b
    have hodd : realErf (σ * -(hH.eigenvalues a - hH.eigenvalues b)) =
        -realErf (σ * (hH.eigenvalues a - hH.eigenvalues b)) := by
      rw [mul_neg, realErf_neg]
    simp only [Matrix.of_apply, Matrix.neg_apply]
    rw [hodd, Complex.ofReal_neg, neg_mul]
  rw [hneg, add_neg_cancel, smul_zero]

lemma hasDerivAt_realErf (x : ℝ) :
    HasDerivAt realErf ((2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x := by
  unfold realErf
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt
  exact hd.const_mul (2 / Real.sqrt Real.pi)

lemma realErf_eq_Ioc_integral (σ ν : ℝ) :
    realErf (σ * ν) =
      (2 / Real.sqrt Real.pi) *
        ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * (σ * ν) := by
  let g : ℝ → ℝ := fun u => realErf (u * (σ * ν))
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g ((2 / Real.sqrt Real.pi) *
        (Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * (σ * ν))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => u * (σ * ν)) (σ * ν) u := by
      simpa using (hasDerivAt_id u).mul_const (σ * ν)
    have h2 := (hasDerivAt_realErf (u * (σ * ν))).comp u h1
    refine h2.congr_deriv ?_
    have : (u * (σ * ν)) ^ 2 = (u * σ) ^ 2 * ν ^ 2 := by ring
    rw [this]; ring
  have hint : IntervalIntegrable (fun u : ℝ =>
      (2 / Real.sqrt Real.pi) * (Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * (σ * ν))) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun u _ => hg_deriv u) hint
  dsimp only [g] at hftc
  rw [one_mul, zero_mul, realErf_zero, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]

lemma erfAdH_eq_Ioc_integral {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {σ : ℝ} (hσ : 0 < σ) (X : Matrix n n ℂ) :
    (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ X) =
      ((2 / Real.sqrt Real.pi : ℝ) : ℂ) •
        ∫ u in Set.Ioc (0 : ℝ) 1, shiftedGauss hH (u * σ) 0 (H * X - X * H) := by
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hcomm_entry : ∀ a b : n,
      (Uᴴ * (H * X - X * H) * U) a b =
        (((hH.eigenvalues a - hH.eigenvalues b : ℝ) : ℂ)) * (Uᴴ * X * U) a b := by
    intro a b
    have hspec : H = U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hH.spectral_theorem]
      simp [Unitary.conjStarAlgAut_apply, U, Function.comp_def, star_eq_conjTranspose]
    have h1 : Uᴴ * (H * X - X * H) * U =
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * X * U) -
          (Uᴴ * X * U) * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · conv_lhs => arg 1; arg 2; arg 1; rw [hspec]
        calc Uᴴ * (U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ * X) * U
            = (Uᴴ * U) * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * X * U) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUstarU, Matrix.one_mul]
      · conv_lhs => arg 1; arg 2; arg 2; rw [hspec]
        calc Uᴴ * (X * (U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ)) * U
            = (Uᴴ * X * U) * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUstarU, Matrix.mul_one]
    rw [h1]
    simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
    push_cast; ring
  have hcont : Continuous (fun u : ℝ => shiftedGauss hH (u * σ) 0 (H * X - X * H)) := by
    unfold shiftedGauss spectralMult
    dsimp only
    refine (continuous_const.mul ?_).mul continuous_const
    exact continuous_matrix_of_entry _ fun a b => by fun_prop
  have hint : Integrable (fun u : ℝ => shiftedGauss hH (u * σ) 0 (H * X - X * H))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hcont.integrableOn_Ioc
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [integral_matrix_apply hint i j]
  let M : Matrix n n ℂ := Uᴴ * X * U
  let M' : Matrix n n ℂ := Uᴴ * (H * X - X * H) * U
  have hpoint : ∀ u : ℝ,
      (shiftedGauss hH (u * σ) 0 (H * X - X * H)) i j =
        ∑ a : n, ∑ b : n,
          (U i a * M a b * Uᴴ b j) *
            (((Real.exp (-((u * σ) ^ 2 * (hH.eigenvalues a - hH.eigenvalues b) ^ 2)) *
              (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ)) := by
    intro u
    change (U * (Matrix.of fun a b =>
        ((Real.exp (-((u * σ) ^ 2 * ((hH.eigenvalues a - hH.eigenvalues b) - 0) ^ 2)) : ℝ) : ℂ) *
          M' a b) * Uᴴ) i j = _
    simp only [Matrix.mul_apply, Matrix.of_apply, sub_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : M' a b = (((hH.eigenvalues a - hH.eigenvalues b : ℝ) : ℂ)) * M a b :=
      hcomm_entry a b
    rw [hc, Complex.ofReal_mul]
    ring
  simp_rw [hpoint]
  have hint_ab : ∀ a b : n,
      Integrable (fun u : ℝ =>
        (U i a * M a b * Uᴴ b j) *
          (((Real.exp (-((u * σ) ^ 2 * (hH.eigenvalues a - hH.eigenvalues b) ^ 2)) *
            (hH.eigenvalues a - hH.eigenvalues b) : ℝ) : ℂ)))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro a b
    exact (Continuous.integrableOn_Ioc (by fun_prop))
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_ab a b]
  have hlhs : ((σ⁻¹ : ℝ) : ℂ) * (erfAdH hH σ X) i j =
      ∑ a : n, ∑ b : n,
        ((σ⁻¹ : ℝ) : ℂ) *
          (U i a *
            (((realErf (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ) * M a b) *
            Uᴴ b j) := by
    change ((σ⁻¹ : ℝ) : ℂ) *
        (U * (Matrix.of fun a b =>
          ((realErf (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ) * M a b) * Uᴴ) i j = _
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.mul_sum]
    trans ∑ b : n, ∑ a : n,
        ((σ⁻¹ : ℝ) : ℂ) *
          (U i a *
            (((realErf (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ) * M a b) *
            Uᴴ b j)
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    · exact Finset.sum_comm
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint_ab a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  let ν := hH.eigenvalues a - hH.eigenvalues b
  have herf : σ⁻¹ * realErf (σ * ν) =
      (2 / Real.sqrt Real.pi) *
        ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * ν := by
    have h1 := realErf_eq_Ioc_integral σ ν
    have hpull : (∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * (σ * ν)) =
        σ * ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * ν := by
      have : (fun u : ℝ => Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * (σ * ν)) =
          fun u : ℝ => σ * (Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * ν) := by funext u; ring
      rw [this, integral_const_mul]
    rw [h1, hpull]
    calc σ⁻¹ * ((2 / Real.sqrt Real.pi) *
          (σ * ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * ν))
        = (σ⁻¹ * σ) * ((2 / Real.sqrt Real.pi) *
            ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * ν) := by ring
      _ = (2 / Real.sqrt Real.pi) *
            ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * ν := by
          rw [inv_mul_cancel₀ hσ.ne', one_mul]
  have hofR : (∫ u in Set.Ioc (0 : ℝ) 1,
      (((Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * ν : ℝ) : ℂ))) =
      (((∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-((u * σ) ^ 2 * ν ^ 2)) * ν) : ℝ) : ℂ) :=
    integral_ofReal
  dsimp only [ν] at herf hofR
  rw [hofR]
  have herfC := congrArg Complex.ofReal herf
  simp only [Complex.ofReal_mul] at herfC
  calc ((σ⁻¹ : ℝ) : ℂ) *
        (U i a *
          (((realErf (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ) * M a b) *
          Uᴴ b j)
      = (U i a * M a b * Uᴴ b j) *
          (((σ⁻¹ : ℝ) : ℂ) * ((realErf (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ)) := by
        ring
    _ = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) *
          ((U i a * M a b * Uᴴ b j) *
            (((∫ u in Set.Ioc (0 : ℝ) 1,
              Real.exp (-((u * σ) ^ 2 * (hH.eigenvalues a - hH.eigenvalues b) ^ 2)) *
                (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ)) := by
        rw [herfC]; ring

/-- Uniform `O(σ)` shell-weight bound for `erfAdH` across all `0 < σ ≤ 1`. -/
theorem erfAdH_allShells {D d p R_H maxDeg m_loc : ℕ} {J_H : ℝ}
    (hd : 0 < d) (hJH : 0 ≤ J_H) (hLoc : GoILocalityInputs D d p R_H maxDeg m_loc J_H)
    (inProf : ℝ → ℝ) (hin : ∀ lam, 0 < lam → 0 < inProf lam) :
    ∃ outProf : ℝ → ℝ, (∀ lam, 0 < lam → 0 < outProf lam) ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        ∀ {J : Type*} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
          (∀ j, 0 ≤ weights j) →
          ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
          ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
            HasAllShellWeights centers weights inProf X →
            HasAllShellWeights centers weights outProf
              (((σ⁻¹ : ℝ) : ℂ) • erfAdH H.total_isHermitian σ X) := by
  classical
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let C_poly : ℝ := (2 * (D : ℝ) + 1) ^ D
  let C_comm : ℝ := 2 * (J_H + 1) * ((maxDeg : ℝ) + 1) * (2 * (D : ℝ) + 1) ^ D
  let outProf' : ℝ → ℝ := fun lam =>
    if hlam : 0 < lam then
      let C_LR := Classical.choose (shiftedGauss_ball_shells hd hLoc lam hlam)
      let v_LR := Classical.choose (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      ((2 / Real.sqrt Real.pi) * (2 / (1 - Real.exp (-lam))) ^ 2 * C_LR *
        (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2)) * C_poly * C_comm *
        Real.exp ((lam + 1) * (R_H : ℝ))) *
        (1 / (1 - Real.exp (-1))) * inProf (lam + 3)
    else 1
  refine ⟨outProf', ?_, ?_⟩
  · intro lam hlam
    dsimp only [outProf']
    split_ifs
    rcases Classical.choose_spec (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      with ⟨hCLR, _hvLR, _⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hin3 : 0 < inProf (lam + 3) := hin _ (by linarith)
    dsimp only [C_poly, C_comm]; positivity
  · intro Λ H hrange hstr hdeg J _ centers weights hw σ hσ0 hσ1 X hX lam hlam
    dsimp only [outProf']
    split_ifs
    let C_LR := Classical.choose (shiftedGauss_ball_shells hd hLoc lam hlam)
    let v_LR := Classical.choose (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
    rcases Classical.choose_spec (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      with ⟨hCLR, hvLR, hball⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hH := H.total_isHermitian
    let C_Φ := (2 / Real.sqrt Real.pi) * (2 / (1 - Real.exp (-lam))) ^ 2 * C_LR *
      (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2)) * C_poly * C_comm *
      Real.exp ((lam + 1) * (R_H : ℝ))
    let Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
      { toFun := fun M => (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ M)
        map_add' := fun M₁ M₂ => by unfold erfAdH; rw [spectralMult_add, smul_add]
        map_smul' := fun c M => by
          unfold erfAdH; simp only [RingHom.id_apply]
          rw [spectralMult_smul, smul_comm (((σ⁻¹ : ℝ) : ℂ)) c] }
    have hlam3 : lam + 2 + 1 = lam + 3 := by ring
    have hres := flatten_linear_ball_to_shells (C_Φ := C_Φ) (δ := 2) Φ centers weights hw
      (by dsimp only [C_Φ, C_poly, C_comm]; positivity) hlam (by norm_num)
      (by rw [hlam3]; exact (hin _ (by linarith)).le) hX fun x r₁ O hO => by
        change HasShellWeights _ _ _ _ (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ O)
        rw [erfAdH_eq_Ioc_integral hH hσ0 O]
        let O' := H.total * O - O * H.total
        rcases comm_localHamiltonian_ball hJH H hrange hstr hdeg x r₁ O hO with ⟨hO'_supp, hO'_norm⟩
        have hO'_le : opNorm O' ≤ C_comm * Real.exp (r₁ : ℝ) * opNorm O := by
          have hpoly := poly_ball_mul_exp_neg_le D r₁
          have hpoly' : ((2 * r₁ + 1 : ℝ) ^ D) ≤ (2 * (D : ℝ) + 1) ^ D * Real.exp (r₁ : ℝ) := by
            calc ((2 * r₁ + 1 : ℝ) ^ D)
                = (((2 * r₁ + 1 : ℝ) ^ D) * Real.exp (-(r₁ : ℝ))) * Real.exp (r₁ : ℝ) := by
                  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
              _ ≤ (2 * (D : ℝ) + 1) ^ D * Real.exp (r₁ : ℝ) :=
                  mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
          refine hO'_norm.trans ?_
          dsimp only [C_comm]
          have hJ1 : J_H ≤ J_H + 1 := by linarith
          have hm1 : (maxDeg : ℝ) ≤ (maxDeg : ℝ) + 1 := by linarith
          have hOnn : 0 ≤ opNorm O := norm_nonneg O
          calc 2 * J_H * (maxDeg : ℝ) * ((2 * r₁ + 1 : ℝ) ^ D) * opNorm O
              ≤ 2 * (J_H + 1) * ((maxDeg : ℝ) + 1) *
                  ((2 * (D : ℝ) + 1) ^ D * Real.exp (r₁ : ℝ)) * opNorm O := by gcongr
            _ = _ := by ring
        let Ku : ℝ := ((2 / (1 - Real.exp (-lam))) * C_LR *
          (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2))) * C_poly * C_comm *
          Real.exp ((lam + 1) * (R_H : ℝ)) * Real.exp ((lam + 2) * (r₁ : ℝ))
        have hKu_nn : 0 ≤ Ku := by dsimp only [Ku, C_poly, C_comm]; positivity
        have hcont : Continuous (fun u : ℝ => shiftedGauss hH (u * σ) 0 O') := by
          unfold shiftedGauss spectralMult
          dsimp only
          refine (continuous_const.mul ?_).mul continuous_const
          exact continuous_matrix_of_entry _ fun a b => by fun_prop
        have hY_int : Integrable (fun u : ℝ => shiftedGauss hH (u * σ) 0 O')
            (volume.restrict (Set.Ioc (0 : ℝ) 1)) := hcont.integrableOn_Ioc
        have hK_int : Integrable (fun _ : ℝ => Ku) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          integrableOn_const (hs := by simp)
        have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
            HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O) Ku lam
              (shiftedGauss hH (u * σ) 0 O') := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have huσ0 : 0 < u * σ := mul_pos hu.1 hσ0
          have huσ1 : u * σ ≤ 1 := by nlinarith [hu.1, hu.2]
          have hb := (hball H hrange hstr hdeg huσ0 0 x (r₁ + R_H) O' hO'_supp).mono_weight
            (by positivity) fun _ => hO'_le
          refine hb.mono_const (fun _ => norm_nonneg O) ?_
          dsimp only [Ku]
          have hpoly_r := poly_one_add_le_mul_exp D (r₁ + R_H)
          rw [Nat.cast_add] at hpoly_r ⊢
          have hsq : 2 * (u * σ) ^ 2 * v_LR ^ 2 ≤ 2 * v_LR ^ 2 := by
            have : (u * σ) ^ 2 ≤ 1 := by nlinarith
            nlinarith
          have hexp1 : Real.exp (2 * (u * σ) ^ 2 * v_LR ^ 2) ≤ Real.exp (2 * v_LR ^ 2) :=
            Real.exp_le_exp.mpr hsq
          have hexp2 : Real.exp ((r₁ : ℝ) + (R_H : ℝ)) *
              Real.exp (lam * ((r₁ : ℝ) + (R_H : ℝ))) * Real.exp (r₁ : ℝ) =
              Real.exp ((lam + 1) * (R_H : ℝ)) * Real.exp ((lam + 2) * (r₁ : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc ((2 / (1 - Real.exp (-lam))) * C_LR *
                (Real.sqrt 2 * Real.exp (2 * (u * σ) ^ 2 * v_LR ^ 2))) *
                (1 + ((r₁ : ℝ) + (R_H : ℝ))) ^ D *
                Real.exp (lam * ((r₁ : ℝ) + (R_H : ℝ))) * (C_comm * Real.exp (r₁ : ℝ))
              ≤ ((2 / (1 - Real.exp (-lam))) * C_LR *
                (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2))) *
                (C_poly * Real.exp ((r₁ : ℝ) + (R_H : ℝ))) *
                Real.exp (lam * ((r₁ : ℝ) + (R_H : ℝ))) * (C_comm * Real.exp (r₁ : ℝ)) := by
                dsimp only [C_poly]
                have hC_nn : 0 ≤ C_comm := by dsimp only [C_comm]; positivity
                gcongr
            _ = (((2 / (1 - Real.exp (-lam))) * C_LR *
                (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2))) * C_poly * C_comm) *
                (Real.exp ((r₁ : ℝ) + (R_H : ℝ)) *
                  Real.exp (lam * ((r₁ : ℝ) + (R_H : ℝ))) * Real.exp (r₁ : ℝ)) := by ring
            _ = _ := by rw [hexp2]; ring
        have hsh := hasShellWeights_integral_ball hd (volume.restrict (Set.Ioc (0 : ℝ) 1)) x
          (norm_nonneg O) hlam _ (fun _ => Ku) hY_int hK_int
          (Filter.Eventually.of_forall fun _ => hKu_nn) hae
        have hint_K : (∫ _ : ℝ in Set.Ioc (0 : ℝ) 1, Ku) = Ku := by
          rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const,
            sub_zero, one_smul]
        rw [hint_K] at hsh
        have hsm := hsh.smul (fun _ => norm_nonneg O) (by positivity)
          (K := 2 / Real.sqrt Real.pi)
          ((2 / Real.sqrt Real.pi : ℝ) : ℂ)
          (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
        refine hsm.mono_const (fun _ => norm_nonneg O) (le_of_eq ?_)
        dsimp only [C_Φ, Ku]; ring
    rwa [hlam3] at hres

lemma tendsto_realErf_atTop : Filter.Tendsto realErf Filter.atTop (nhds 1) := by
  unfold realErf
  have hg_eq : (fun t : ℝ => Real.exp (-(t ^ 2))) =
      fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2) := by
    funext t; simp
  have hg_int : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi 0) := by
    rw [hg_eq]
    exact (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
  have htend := intervalIntegral_tendsto_integral_Ioi 0 hg_int Filter.tendsto_id
  have hval : (∫ t : ℝ in Set.Ioi 0, Real.exp (-(t ^ 2))) = Real.sqrt Real.pi / 2 := by
    rw [hg_eq, integral_gaussian_Ioi 1, div_one]
  rw [hval] at htend
  have hmul := htend.const_mul (2 / Real.sqrt Real.pi)
  have hcancel : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    have hne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp
  rwa [hcancel] at hmul

lemma exp_mul_realErfc_eq_Ioi_integral {σ : ℝ} (hσ : 0 < σ) (ν : ℝ) :
    Real.exp (ν / 2) * realErfc (σ * ν) =
      (2 * σ / Real.sqrt Real.pi) * Real.exp (1 / (16 * σ ^ 2)) *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(u / 2)) *
            Real.exp (-(σ ^ 2 * (ν - (1 / (4 * σ ^ 2) - u)) ^ 2)) := by
  let g : ℝ → ℝ := fun u => realErf (σ * (ν + u)) - 1
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((2 * σ / Real.sqrt Real.pi) *
        Real.exp (-(σ ^ 2 * (ν + u) ^ 2))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => σ * (ν + u)) σ u := by
      have := ((hasDerivAt_id u).const_add ν).const_mul σ
      simpa using this
    have h2 := ((hasDerivAt_realErf (σ * (ν + u))).comp u h1).sub_const 1
    refine h2.congr_deriv ?_
    have : (σ * (ν + u)) ^ 2 = σ ^ 2 * (ν + u) ^ 2 := by ring
    rw [this]; ring
  have hg_tend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun u : ℝ => σ * (ν + u)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hσ
        (Filter.tendsto_atTop_add_const_left Filter.atTop ν Filter.tendsto_id)
    have hcomp := (tendsto_realErf_atTop.comp hlin).sub_const 1
    simpa [g] using hcomp
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv
    (fun u _ => by positivity) hg_tend
  have hg0 : 0 - g 0 = realErfc (σ * ν) := by
    dsimp only [g, realErfc]; rw [add_zero]; ring
  rw [hg0] at hftc
  rw [← hftc, ← integral_const_mul]
  have hrew : (fun u : ℝ =>
      Real.exp (ν / 2) * ((2 * σ / Real.sqrt Real.pi) * Real.exp (-(σ ^ 2 * (ν + u) ^ 2)))) =
      fun u : ℝ =>
        ((2 * σ / Real.sqrt Real.pi) * Real.exp (1 / (16 * σ ^ 2))) *
          (Real.exp (-(u / 2)) *
            Real.exp (-(σ ^ 2 * (ν - (1 / (4 * σ ^ 2) - u)) ^ 2))) := by
    funext u
    have hexp : Real.exp (ν / 2) * Real.exp (-(σ ^ 2 * (ν + u) ^ 2)) =
        Real.exp (1 / (16 * σ ^ 2)) *
          (Real.exp (-(u / 2)) *
            Real.exp (-(σ ^ 2 * (ν - (1 / (4 * σ ^ 2) - u)) ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hne : σ ≠ 0 := hσ.ne'
      field_simp
      ring
    calc Real.exp (ν / 2) * ((2 * σ / Real.sqrt Real.pi) * Real.exp (-(σ ^ 2 * (ν + u) ^ 2)))
        = (2 * σ / Real.sqrt Real.pi) * (Real.exp (ν / 2) * Real.exp (-(σ ^ 2 * (ν + u) ^ 2))) := by
          ring
      _ = _ := by rw [hexp]; ring
  rw [hrew, integral_const_mul]

lemma integrableOn_and_integral_exp_neg_half_Ioi :
    IntegrableOn (fun u : ℝ => Real.exp (-(u / 2))) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u / 2))) = 2 := by
  let g : ℝ → ℝ := fun u => -2 * Real.exp (-(u / 2))
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-(u / 2))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x / 2)) (-(1 / 2 : ℝ)) u := by
      have heq : (fun x : ℝ => -(x / 2)) = fun x : ℝ => (-(1 / 2 : ℝ)) * x := by
        funext x; ring
      rw [heq]
      simpa using (hasDerivAt_id u).const_mul (-(1 / 2 : ℝ))
    have h2 := h1.exp.const_mul (-2 : ℝ)
    refine h2.congr_deriv (by ring)
  have hg_tend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => (1 / 2 : ℝ) * u) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun u : ℝ => -(u / 2)) Filter.atTop Filter.atBot := by
      have : (fun u : ℝ => -(u / 2)) = fun u : ℝ => -((1 / 2 : ℝ) * u) := by funext u; ring
      rw [this]
      exact Filter.tendsto_neg_atTop_atBot.comp h1
    have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul (-2 : ℝ)
    simpa [g] using h3
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hg_deriv (fun _ _ => Real.exp_nonneg _) hg_tend, ?_⟩
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv
    (fun _ _ => Real.exp_nonneg _) hg_tend
  rw [hftc]
  dsimp only [g]
  simp

lemma expErfcAdH_eq_Ioi_integral {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {σ : ℝ} (hσ : 0 < σ) (X : Matrix n n ℂ) :
    expErfcAdH hH σ X =
      (((2 * σ / Real.sqrt Real.pi) * Real.exp (1 / (16 * σ ^ 2)) : ℝ) : ℂ) •
        ∫ u in Set.Ioi (0 : ℝ),
          ((Real.exp (-(u / 2)) : ℝ) : ℂ) •
            shiftedGauss hH σ (1 / (4 * σ ^ 2) - u) X := by
  rcases integrableOn_and_integral_exp_neg_half_Ioi with ⟨hexp_int, _⟩
  have hcont : Continuous (fun u : ℝ =>
      ((Real.exp (-(u / 2)) : ℝ) : ℂ) • shiftedGauss hH σ (1 / (4 * σ ^ 2) - u) X) := by
    refine (Complex.continuous_ofReal.comp (by fun_prop)).smul ?_
    unfold shiftedGauss spectralMult
    dsimp only
    refine (continuous_const.mul ?_).mul continuous_const
    exact continuous_matrix_of_entry _ fun a b => by fun_prop
  have hint : Integrable (fun u : ℝ =>
      ((Real.exp (-(u / 2)) : ℝ) : ℂ) • shiftedGauss hH σ (1 / (4 * σ ^ 2) - u) X)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Integrable.mono' (hexp_int.const_mul (hsNorm X))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (opNorm_shiftedGauss_le_hsNorm hH σ _ X) (Real.exp_nonneg _)
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [integral_matrix_apply hint i j]
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let M : Matrix n n ℂ := Uᴴ * X * U
  have hpoint : ∀ u : ℝ,
      (((Real.exp (-(u / 2)) : ℝ) : ℂ) • shiftedGauss hH σ (1 / (4 * σ ^ 2) - u) X) i j =
        ∑ a : n, ∑ b : n,
          (U i a * M a b * Uᴴ b j) *
            (((Real.exp (-(u / 2)) *
              Real.exp (-(σ ^ 2 * ((hH.eigenvalues a - hH.eigenvalues b) -
                (1 / (4 * σ ^ 2) - u)) ^ 2)) : ℝ) : ℂ)) := by
    intro u
    change (((Real.exp (-(u / 2)) : ℝ) : ℂ) •
        (U * (Matrix.of fun a b =>
          ((Real.exp (-(σ ^ 2 * ((hH.eigenvalues a - hH.eigenvalues b) -
            (1 / (4 * σ ^ 2) - u)) ^ 2)) : ℝ) : ℂ) * M a b) * Uᴴ)) i j = _
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.mul_sum]
    trans ∑ b : n, ∑ a : n,
        (U i a * M a b * Uᴴ b j) *
          (((Real.exp (-(u / 2)) *
            Real.exp (-(σ ^ 2 * ((hH.eigenvalues a - hH.eigenvalues b) -
              (1 / (4 * σ ^ 2) - u)) ^ 2)) : ℝ) : ℂ))
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul]; ring
    · exact Finset.sum_comm
  simp_rw [hpoint]
  have hint_ab : ∀ a b : n,
      Integrable (fun u : ℝ =>
        (U i a * M a b * Uᴴ b j) *
          (((Real.exp (-(u / 2)) *
            Real.exp (-(σ ^ 2 * ((hH.eigenvalues a - hH.eigenvalues b) -
              (1 / (4 * σ ^ 2) - u)) ^ 2)) : ℝ) : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro a b
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' hexp_int
      (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (Real.exp_nonneg _) ?_
    exact Real.exp_le_one_iff.mpr
      (by nlinarith [sq_nonneg ((hH.eigenvalues a - hH.eigenvalues b) - (1 / (4 * σ ^ 2) - u)),
        sq_nonneg σ])
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_ab a b]
  have hlhs : (expErfcAdH hH σ X) i j =
      ∑ a : n, ∑ b : n,
        (U i a * M a b * Uᴴ b j) *
          (((Real.exp ((hH.eigenvalues a - hH.eigenvalues b) / 2) *
            realErfc (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ)) := by
    change (U * (Matrix.of fun a b =>
        ((Real.exp ((hH.eigenvalues a - hH.eigenvalues b) / 2) *
          realErfc (σ * (hH.eigenvalues a - hH.eigenvalues b)) : ℝ) : ℂ) * M a b) * Uᴴ) i j = _
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint_ab a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  have hofR : (∫ u in Set.Ioi (0 : ℝ),
      (((Real.exp (-(u / 2)) *
        Real.exp (-(σ ^ 2 * ((hH.eigenvalues a - hH.eigenvalues b) -
          (1 / (4 * σ ^ 2) - u)) ^ 2)) : ℝ) : ℂ))) =
      (((∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-(u / 2)) *
          Real.exp (-(σ ^ 2 * ((hH.eigenvalues a - hH.eigenvalues b) -
            (1 / (4 * σ ^ 2) - u)) ^ 2))) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofR]
  have herfc := congrArg Complex.ofReal
    (exp_mul_realErfc_eq_Ioi_integral hσ (hH.eigenvalues a - hH.eigenvalues b))
  simp only [Complex.ofReal_mul] at herfc ⊢
  rw [herfc]
  ring

/-- `expErfcAdH` preserves `HasAllShellWeights` for any fixed `0 < σ ≤ 1`. -/
theorem expErfcAdH_allShells {D d p R_H maxDeg m_loc : ℕ} {J_H : ℝ}
    (hd : 0 < d) (hLoc : GoILocalityInputs D d p R_H maxDeg m_loc J_H)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (inProf : ℝ → ℝ) (hin : ∀ lam, 0 < lam → 0 < inProf lam) :
    ∃ outProf : ℝ → ℝ, (∀ lam, 0 < lam → 0 < outProf lam) ∧
      ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ),
        H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
        ∀ {J : Type*} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
          (∀ j, 0 ≤ weights j) →
          ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
            HasAllShellWeights centers weights inProf X →
            HasAllShellWeights centers weights outProf
              (expErfcAdH H.total_isHermitian σ X) := by
  classical
  have h1e : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let outProf : ℝ → ℝ := fun lam =>
    if hlam : 0 < lam then
      let C_LR := Classical.choose (shiftedGauss_ball_shells hd hLoc lam hlam)
      let v_LR := Classical.choose (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      ((((2 * σ / Real.sqrt Real.pi) * Real.exp (1 / (16 * σ ^ 2))) *
        ((2 / (1 - Real.exp (-lam))) ^ 2 * 2 * C_LR * (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2)))) *
        (2 * (D : ℝ) + 1) ^ D) *
        (1 / (1 - Real.exp (-(1 / 2 : ℝ)))) * inProf (lam + 1)
    else 1
  refine ⟨outProf, ?_, ?_⟩
  · intro lam hlam
    dsimp only [outProf]
    split_ifs
    rcases Classical.choose_spec (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      with ⟨hCLR, _hvLR, _⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hin1 : 0 < inProf (lam + 1) := hin _ (by linarith)
    positivity
  · intro Λ H hrange hstr hdeg J _ centers weights hw X hX lam hlam
    dsimp only [outProf]
    split_ifs
    let C_LR := Classical.choose (shiftedGauss_ball_shells hd hLoc lam hlam)
    let v_LR := Classical.choose (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
    rcases Classical.choose_spec (Classical.choose_spec (shiftedGauss_ball_shells hd hLoc lam hlam))
      with ⟨hCLR, hvLR, hball⟩
    have h1l : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hH := H.total_isHermitian
    rcases integrableOn_and_integral_exp_neg_half_Ioi with ⟨hexp_int, hexp_val⟩
    let C_Φ := ((2 * σ / Real.sqrt Real.pi) * Real.exp (1 / (16 * σ ^ 2))) *
      ((2 / (1 - Real.exp (-lam))) ^ 2 * 2 * C_LR * (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2)))
    let Φ : Matrix (Config Λ d) (Config Λ d) ℂ →ₗ[ℂ] Matrix (Config Λ d) (Config Λ d) ℂ :=
      { toFun := expErfcAdH hH σ
        map_add' := spectralMult_add _ _
        map_smul' := spectralMult_smul _ _ }
    have hres := flatten_linear_ball_poly_to_shells (C_Φ := C_Φ) (δ := 0) Φ centers weights hw
      (by dsimp only [C_Φ]; positivity) hlam le_rfl
      (by rw [add_zero]; exact (hin _ (by linarith)).le) hX
      fun x r₁ O hO => by
        change HasShellWeights _ _ _ _ (expErfcAdH hH σ O)
        rw [expErfcAdH_eq_Ioi_integral hH hσ0 O]
        let C_sg := (2 / (1 - Real.exp (-lam))) * C_LR *
          (Real.sqrt 2 * Real.exp (2 * v_LR ^ 2)) *
          (1 + (r₁ : ℝ)) ^ D * Real.exp (lam * (r₁ : ℝ))
        let Ku : ℝ → ℝ := fun u => Real.exp (-(u / 2)) * C_sg
        have hKu_int : Integrable Ku (volume.restrict (Set.Ioi (0 : ℝ))) :=
          hexp_int.mul_const C_sg
        have hcont : Continuous (fun u : ℝ =>
            ((Real.exp (-(u / 2)) : ℝ) : ℂ) • shiftedGauss hH σ (1 / (4 * σ ^ 2) - u) O) := by
          refine (Complex.continuous_ofReal.comp (by fun_prop)).smul ?_
          unfold shiftedGauss spectralMult
          dsimp only
          refine (continuous_const.mul ?_).mul continuous_const
          exact continuous_matrix_of_entry _ fun a b => by fun_prop
        have hY_int : Integrable (fun u : ℝ =>
            ((Real.exp (-(u / 2)) : ℝ) : ℂ) • shiftedGauss hH σ (1 / (4 * σ ^ 2) - u) O)
            (volume.restrict (Set.Ioi (0 : ℝ))) := by
          refine Integrable.mono' (hexp_int.const_mul (hsNorm O))
            hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right (opNorm_shiftedGauss_le_hsNorm hH σ _ O) (Real.exp_nonneg _)
        have hY_sh : ∀ u : ℝ,
            HasShellWeights (fun _ : Unit => x) (fun _ => opNorm O) (Ku u) lam
              (((Real.exp (-(u / 2)) : ℝ) : ℂ) • shiftedGauss hH σ (1 / (4 * σ ^ 2) - u) O) := by
          intro u
          have hb := hball H hrange hstr hdeg hσ0 (1 / (4 * σ ^ 2) - u) x r₁ O hO
          have hsm := hb.smul (fun _ => norm_nonneg O) (by positivity)
            (K := Real.exp (-(u / 2)))
            ((Real.exp (-(u / 2)) : ℝ) : ℂ)
            (by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)])
          refine hsm.mono_const (fun _ => norm_nonneg O) ?_
          dsimp only [Ku, C_sg]
          have hsq : 2 * σ ^ 2 * v_LR ^ 2 ≤ 2 * v_LR ^ 2 := by
            have : σ ^ 2 ≤ 1 := by nlinarith
            nlinarith
          have hexp1 : Real.exp (2 * σ ^ 2 * v_LR ^ 2) ≤ Real.exp (2 * v_LR ^ 2) :=
            Real.exp_le_exp.mpr hsq
          gcongr
        have hsh := hasShellWeights_integral_ball hd (volume.restrict (Set.Ioi (0 : ℝ))) x
          (norm_nonneg O) hlam _ Ku hY_int hKu_int
          (Filter.Eventually.of_forall fun u => by dsimp only [Ku, C_sg]; positivity)
          (Filter.Eventually.of_forall hY_sh)
        have hKu_val : (∫ u : ℝ in Set.Ioi (0 : ℝ), Ku u) = 2 * C_sg := by
          dsimp only [Ku]
          rw [integral_mul_const, hexp_val]
        rw [hKu_val] at hsh
        have hsm2 := hsh.smul (fun _ => norm_nonneg O) (by dsimp only [C_sg]; positivity)
          (K := (2 * σ / Real.sqrt Real.pi) * Real.exp (1 / (16 * σ ^ 2)))
          (((2 * σ / Real.sqrt Real.pi) * Real.exp (1 / (16 * σ ^ 2)) : ℝ) : ℂ)
          (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
        refine hsm2.mono_const (fun _ => norm_nonneg O) (le_of_eq ?_)
        rw [add_zero]; dsimp only [C_Φ, C_sg]; ring
    rw [add_zero] at hres
    exact hres

/-! ### Local operator embedding `embedLocal`, `tensorString`, canonical fields, and `IsAdmissibleLineEvol` -/

/-- Embed a local matrix on `Config (S ∩ Λ) d` as `O_loc ⊗ I_{Λ \ S}` on `Config Λ d`. -/
def embedLocal {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ) :
    Matrix (Config Λ d) (Config Λ d) ℂ :=
  fun p q =>
    if ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x then
      O_loc (fun y => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
            (fun y => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)
    else 0

lemma supportedOn_embedLocal {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ) :
    SupportedOn S (embedLocal S O_loc) :=
  ⟨O_loc, fun _ _ => rfl⟩

lemma embedLocal_one {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D)) :
    embedLocal (D := D) (d := d) (Λ := Λ) S 1 = 1 := by
  ext p q
  unfold embedLocal
  by_cases hout : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [ite_true hout]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hin_ne : (fun y : {y // y ∈ S ∩ Λ} => p ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) ≠
          (fun y : {y // y ∈ S ∩ Λ} => q ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) := by
        intro heq
        apply hpq
        funext x
        by_cases hxS : x.1 ∈ S
        · exact congrFun heq ⟨x.1, Finset.mem_inter.mpr ⟨hxS, x.2⟩⟩
        · exact hout x hxS
      simp [hpq, hin_ne]
  · rw [ite_false hout]
    have hpq : p ≠ q := fun heq => hout fun x _ => congrFun heq x
    simp [hpq]

lemma embedLocal_conjTranspose {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ) :
    (embedLocal S O_loc)ᴴ = embedLocal S O_locᴴ := by
  ext p q
  simp only [conjTranspose_apply, embedLocal]
  have hiff : (∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → q x = p x) ↔
      (∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x) :=
    ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩
  by_cases h : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [ite_true (hiff.mpr h), ite_true h]
  · rw [ite_false (mt hiff.mp h), ite_false h, star_zero]

lemma embedLocal_mul {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (A_loc B_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ) :
    embedLocal S A_loc * embedLocal S B_loc = embedLocal S (A_loc * B_loc) := by
  let e := equivSplitCfg (D := D) (d := d) (Λ := Λ) S
  ext p q
  simp only [Matrix.mul_apply, embedLocal]
  by_cases h : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [ite_true h, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right,
      Finset.sum_eq_single (e p).2]
    · refine Finset.sum_congr rfl fun r_in _ => ?_
      have h1 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = e.symm (r_in, (e p).2) x := by
        intro x hxS; simp [e, equivSplitCfg, hxS]
      have h2 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → e.symm (r_in, (e p).2) x = q x := by
        intro x hxS; simp [e, equivSplitCfg, hxS, h x hxS]
      rw [ite_true h1, ite_true h2]
      have hr : (fun y : {y // y ∈ S ∩ Λ} =>
          e.symm (r_in, (e p).2) ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) = r_in := by
        funext y
        have hyS : y.1 ∈ S := (Finset.mem_inter.mp y.2).1
        simp [e, equivSplitCfg, hyS]
      rw [hr]
    · intro r_out _ hne
      apply Finset.sum_eq_zero; intro r_in _
      have hnot : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S →
          p x = e.symm (r_in, r_out) x := by
        intro hall
        apply hne; symm; funext z
        have hzS : z.1 ∉ S := (Finset.mem_sdiff.mp z.2).2
        have := hall ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ hzS
        simpa [e, equivSplitCfg, hzS] using this
      rw [ite_false hnot, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [ite_false h]
    apply Finset.sum_eq_zero; intro r _
    by_cases h1 : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = r x
    · have hnot2 : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → r x = q x :=
        fun h2 => h fun x hx => (h1 x hx).trans (h2 x hx)
      rw [ite_false hnot2, mul_zero]
    · rw [ite_false h1, zero_mul]

lemma opNorm_embedLocal_le {D d : ℕ} {Λ : Finset (Site D)} (S : Finset (Site D))
    (O_loc : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ) :
    opNorm (embedLocal S O_loc) ≤ opNorm O_loc := by
  rw [opNorm_le_iff_sum_sq _ (show 0 ≤ opNorm O_loc from norm_nonneg O_loc)]
  intro v
  let e := equivSplitCfg (D := D) (d := d) (Λ := Λ) S
  have hO : ∀ u : Config (S ∩ Λ) d → ℂ,
      ∑ p_in : Config (S ∩ Λ) d, ‖(O_loc *ᵥ u) p_in‖ ^ 2 ≤
        (opNorm O_loc) ^ 2 * ∑ q_in : Config (S ∩ Λ) d, ‖u q_in‖ ^ 2 :=
    (opNorm_le_iff_sum_sq O_loc (norm_nonneg O_loc)).mp le_rfl
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun p_out _ => ?_
  have hentry : ∀ p_in : Config (S ∩ Λ) d,
      ((embedLocal S O_loc) *ᵥ v) (e.symm (p_in, p_out)) =
        (O_loc *ᵥ fun q_in => v (e.symm (q_in, p_out))) p_in := by
    intro p_in
    simp only [Matrix.mulVec, dotProduct, embedLocal]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right, Finset.sum_eq_single p_out]
    · refine Finset.sum_congr rfl fun q_in _ => ?_
      have hout : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S →
          e.symm (p_in, p_out) x = e.symm (q_in, p_out) x := by
        intro x hxS; simp [e, equivSplitCfg, hxS]
      rw [ite_true hout]
      have hp : (fun y : {y // y ∈ S ∩ Λ} =>
          e.symm (p_in, p_out) ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) = p_in := by
        funext y; simp [e, equivSplitCfg, (Finset.mem_inter.mp y.2).1]
      have hq : (fun y : {y // y ∈ S ∩ Λ} =>
          e.symm (q_in, p_out) ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) = q_in := by
        funext y; simp [e, equivSplitCfg, (Finset.mem_inter.mp y.2).1]
      rw [hp, hq]
    · intro q_out _ hne
      apply Finset.sum_eq_zero; intro q_in _
      have hnot : ¬ ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S →
          e.symm (p_in, p_out) x = e.symm (q_in, q_out) x := by
        intro hall; apply hne; symm; funext z
        have hzS : z.1 ∉ S := (Finset.mem_sdiff.mp z.2).2
        have := hall ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ hzS
        simpa [e, equivSplitCfg, hzS] using this
      rw [ite_false hnot, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hentry]
  exact hO (fun q_in => v (e.symm (q_in, p_out)))

/-- Local matrix of a tensor string `s` restricted to `S ∩ Λ` (when `stringSupp s ⊆ S`). -/
def localStringMatrix {D d : ℕ} {Λ : Finset (Site D)} (B : SiteBasis d) (S : Finset (Site D))
    (s : StringIdx Λ d) : Matrix (Config (S ∩ Λ) d) (Config (S ∩ Λ) d) ℂ :=
  fun p₀ q₀ =>
    ∏ y : {y : Site D // y ∈ S ∩ Λ},
      B.elem (s ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (p₀ y) (q₀ y)

lemma tensorString_eq_embedLocal {D d : ℕ} {Λ : Finset (Site D)} (B : SiteBasis d)
    {S : Finset (Site D)} {s : StringIdx Λ d} (hsub : stringSupp s ⊆ S) :
    tensorString B s = embedLocal S (localStringMatrix B S s) := by
  have hd2 := B.hd
  have hzero_elem : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → B.elem (s x) = 1 := by
    intro x hxS
    have hx_not_supp : x.1 ∉ stringSupp s := fun h => hxS (hsub h)
    have hsx0 : (s x).val = 0 := by
      by_contra hne
      apply hx_not_supp
      unfold stringSupp
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩, rfl⟩
    have hsx_eq : s x = ⟨0, by nlinarith⟩ := Fin.ext hsx0
    rw [hsx_eq, B.elem_zero]
  ext p q
  unfold tensorString embedLocal localStringMatrix
  by_cases hout : ∀ x : {x : Site D // x ∈ Λ}, x.1 ∉ S → p x = q x
  · rw [ite_true hout]
    have hsplit : (∏ x : {x : Site D // x ∈ Λ}, B.elem (s x) (p x) (q x)) =
        (∏ x ∈ Finset.univ.filter (fun x : {x : Site D // x ∈ Λ} => x.1 ∈ S),
          B.elem (s x) (p x) (q x)) *
        (∏ x ∈ Finset.univ.filter (fun x : {x : Site D // x ∈ Λ} => x.1 ∉ S),
          B.elem (s x) (p x) (q x)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun x : {x : Site D // x ∈ Λ} => x.1 ∈ S)]
    rw [hsplit]
    have hprod_out : (∏ x ∈ Finset.univ.filter (fun x : {x : Site D // x ∈ Λ} => x.1 ∉ S),
        B.elem (s x) (p x) (q x)) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hxS : x.1 ∉ S := (Finset.mem_filter.mp hx).2
      rw [hzero_elem x hxS, hout x hxS, one_apply_eq]
    rw [hprod_out, mul_one]
    refine Finset.prod_bij (fun x hx => (⟨x.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩⟩ :
        {y : Site D // y ∈ S ∩ Λ}))
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ heq => Subtype.ext
        (congrArg (Subtype.val : {y : Site D // y ∈ S ∩ Λ} → Site D) heq))
      (fun y _ => ⟨⟨y.1, (Finset.mem_inter.mp y.2).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp y.2).1⟩,
        Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  · rw [ite_false hout]
    push Not at hout
    rcases hout with ⟨x, hxS, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    rw [hzero_elem x hxS, one_apply_ne hne]

lemma supportedOn_tensorString {D d : ℕ} {Λ : Finset (Site D)} (B : SiteBasis d)
    (s : StringIdx Λ d) : SupportedOn (stringSupp s) (tensorString B s) := by
  rw [tensorString_eq_embedLocal B (Finset.Subset.refl _)]
  exact supportedOn_embedLocal _ _

lemma tensorString_isHermitian {D d : ℕ} {Λ : Finset (Site D)} (B : SiteBasis d)
    (s : StringIdx Λ d) : (tensorString B s).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, tensorString, star_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hh := (B.elem_herm (s x)).eq
  exact congrFun (congrFun hh (p x)) (q x)

lemma opNorm_tensorString_le_of_subset {D d : ℕ} {Λ : Finset (Site D)} (B : SiteBasis d)
    {S : Finset (Site D)} {s : StringIdx Λ d} (hsub : stringSupp s ⊆ S) :
    opNorm (tensorString B s) ≤ (d : ℝ) ^ (2 * (S ∩ Λ).card) := by
  have hd2 := B.hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have helem_le : ∀ (a : Fin (d ^ 2)) (i j : Fin d), ‖B.elem a i j‖ ≤ (d : ℝ) := by
    intro a i j
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hsum : ∑ i' : Fin d, ∑ j' : Fin d, ‖B.elem a i' j'‖ ^ 2 = (d : ℝ) := by
      rw [← trace_conjTranspose_mul_self_eq_sum (B.elem a), (B.elem_herm a).eq,
        B.orthonormal a a, ite_true rfl]
      simp
    have h1 : ‖B.elem a i j‖ ^ 2 ≤ ∑ j' : Fin d, ‖B.elem a i j'‖ ^ 2 :=
      Finset.single_le_sum (f := fun j' : Fin d => ‖B.elem a i j'‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, ‖B.elem a i j'‖ ^ 2 ≤
        ∑ i' : Fin d, ∑ j' : Fin d, ‖B.elem a i' j'‖ ^ 2 :=
      Finset.single_le_sum (f := fun i' : Fin d => ∑ j' : Fin d, ‖B.elem a i' j'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    exact (h1.trans h2).trans (hsum ▸ hdd)
  rw [tensorString_eq_embedLocal B hsub]
  refine (opNorm_embedLocal_le S _).trans ((opNorm_le_hsNorm _).trans ?_)
  let k := (S ∩ Λ).card
  refine (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp ?_
  rw [hsNorm_sq, trace_conjTranspose_mul_self_eq_sum]
  have hentry_sq : ∀ p₀ q₀ : Config (S ∩ Λ) d,
      ‖localStringMatrix B S s p₀ q₀‖ ^ 2 ≤ ((d : ℝ) ^ k) ^ 2 := by
    intro p₀ q₀
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    unfold localStringMatrix
    rw [norm_prod]
    calc (∏ y : {y : Site D // y ∈ S ∩ Λ},
            ‖B.elem (s ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (p₀ y) (q₀ y)‖)
        ≤ ∏ _y : {y : Site D // y ∈ S ∩ Λ}, (d : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun y _ => helem_le _ _ _
      _ = (d : ℝ) ^ k := by simp [k]
  have hcard : Fintype.card (Config (S ∩ Λ) d) = d ^ k := by
    simp [k, Fintype.card_pi, Fintype.card_fin]
  calc ∑ p₀ : Config (S ∩ Λ) d, ∑ q₀ : Config (S ∩ Λ) d, ‖localStringMatrix B S s p₀ q₀‖ ^ 2
      ≤ ∑ _p₀ : Config (S ∩ Λ) d, ∑ _q₀ : Config (S ∩ Λ) d, ((d : ℝ) ^ k) ^ 2 :=
        Finset.sum_le_sum fun p₀ _ => Finset.sum_le_sum fun q₀ _ => hentry_sq p₀ q₀
    _ = ((d ^ k : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * ((d : ℝ) ^ k) ^ 2) := by
        simp [hcard]
    _ = ((d : ℝ) ^ (2 * k)) ^ 2 := by
        push_cast
        rw [two_mul, pow_add]
        ring

lemma trace_localStringMatrix_mul {D d : ℕ} {Λ : Finset (Site D)} (B : SiteBasis d)
    (S : Finset (Site D)) {s₁ s₂ : StringIdx Λ d}
    (hs₁ : stringSupp s₁ ⊆ S) (hs₂ : stringSupp s₂ ⊆ S) :
    (localStringMatrix B S s₁ * localStringMatrix B S s₂).trace =
      if s₁ = s₂ then ((d : ℂ) ^ (S ∩ Λ).card) else 0 := by
  have hd2 := B.hd
  let eProd : (Config (S ∩ Λ) d × Config (S ∩ Λ) d) ≃ ({y : Site D // y ∈ S ∩ Λ} → Fin d × Fin d) :=
    { toFun := fun pq y => (pq.1 y, pq.2 y)
      invFun := fun f => (fun y => (f y).1, fun y => (f y).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htr : (localStringMatrix B S s₁ * localStringMatrix B S s₂).trace =
      ∏ y : {y : Site D // y ∈ S ∩ Λ},
        (B.elem (s₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) *
          B.elem (s₂ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩)).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, localStringMatrix]
    trans ∑ pq : Config (S ∩ Λ) d × Config (S ∩ Λ) d,
        (∏ y : {y : Site D // y ∈ S ∩ Λ},
          B.elem (s₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (pq.1 y) (pq.2 y)) *
        (∏ y : {y : Site D // y ∈ S ∩ Λ},
          B.elem (s₂ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (pq.2 y) (pq.1 y))
    · exact (Fintype.sum_prod_type (f := fun pq : Config (S ∩ Λ) d × Config (S ∩ Λ) d =>
        (∏ y : {y : Site D // y ∈ S ∩ Λ},
          B.elem (s₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (pq.1 y) (pq.2 y)) *
        (∏ y : {y : Site D // y ∈ S ∩ Λ},
          B.elem (s₂ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (pq.2 y) (pq.1 y)))).symm
    · let g_prod : ({y : Site D // y ∈ S ∩ Λ} → Fin d × Fin d) → ℂ := fun f =>
        ∏ y : {y : Site D // y ∈ S ∩ Λ},
          (B.elem (s₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (f y).1 (f y).2 *
            B.elem (s₂ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (f y).2 (f y).1)
      have hprod_mul : ∀ pq : Config (S ∩ Λ) d × Config (S ∩ Λ) d,
          (∏ y : {y : Site D // y ∈ S ∩ Λ},
            B.elem (s₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (pq.1 y) (pq.2 y)) *
          (∏ y : {y : Site D // y ∈ S ∩ Λ},
            B.elem (s₂ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) (pq.2 y) (pq.1 y)) =
          g_prod (eProd pq) :=
        fun _ => Finset.prod_mul_distrib.symm
      simp_rw [hprod_mul]
      rw [Equiv.sum_comp eProd g_prod]
      dsimp only [g_prod]
      trans ∏ y : {y : Site D // y ∈ S ∩ Λ},
          ∑ ab : Fin d × Fin d,
            (B.elem (s₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) ab.1 ab.2 *
              B.elem (s₂ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) ab.2 ab.1)
      · exact (Fintype.prod_sum (fun (y : {y : Site D // y ∈ S ∩ Λ}) (ab : Fin d × Fin d) =>
          B.elem (s₁ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) ab.1 ab.2 *
            B.elem (s₂ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩) ab.2 ab.1)).symm
      · refine Finset.prod_congr rfl fun y _ => ?_
        rw [Fintype.sum_prod_type]
  rw [htr]
  simp_rw [B.orthonormal]
  by_cases heq : s₁ = s₂
  · subst heq
    simp
  · rw [ite_false heq]
    have hex : ∃ z : {x : Site D // x ∈ Λ}, s₁ z ≠ s₂ z := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    rcases hex with ⟨z, hz_ne⟩
    have hzS : z.1 ∈ S := by
      by_cases h1 : (s₁ z).val ≠ 0
      · exact hs₁ (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1⟩, rfl⟩)
      · push Not at h1
        have h2 : (s₂ z).val ≠ 0 := fun h20 => hz_ne (Fin.ext (h1.trans h20.symm))
        exact hs₂ (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, h2⟩, rfl⟩)
    let y₀ : {y : Site D // y ∈ S ∩ Λ} := ⟨z.1, Finset.mem_inter.mpr ⟨hzS, z.2⟩⟩
    refine Finset.prod_eq_zero (Finset.mem_univ y₀) ?_
    have hzy : (⟨y₀.1, (Finset.mem_inter.mp y₀.2).2⟩ : {x : Site D // x ∈ Λ}) = z :=
      Subtype.ext rfl
    rw [hzy, ite_false hz_ne]

/-! ### Canonical fields, shell-weight profiles, and `IsAdmissibleLineEvol` -/

noncomputable def fieldProfile (D d R_A : ℕ) (lam : ℝ) : ℝ :=
  ((d : ℝ) ^ (2 * (2 * R_A + 1) ^ D)) * Real.exp (lam * (R_A : ℝ))

lemma fieldProfile_pos {D d R_A : ℕ} (hd : 0 < d) {lam : ℝ} (_hlam : 0 < lam) :
    0 < fieldProfile D d R_A lam := by
  unfold fieldProfile
  positivity

theorem complexCanonicalField_allShells {D d R_A : ℕ} {Λ : Finset (Site D)}
    {B : SiteBasis d} (G : ComplexCanonicalField (Λ := Λ) B)
    (hrange : G.maxRange ≤ R_A) :
    HasAllShellWeights G.center (fun j => ‖G.coeff j‖) (fieldProfile D d R_A)
      (G.toMatrix - G.scalar • 1) := by
  intro lam _hlam
  have hd2 := B.hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  let r₀ : Fin (R_A + 1) := ⟨R_A, Nat.lt_succ_self R_A⟩
  refine ⟨R_A, fun j r => if r = r₀ then G.coeff j • tensorString B (G.idx j) else 0,
    ?_, ?_, ?_⟩
  · unfold ComplexCanonicalField.toMatrix
    rw [add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j r
    dsimp only
    split_ifs with hr
    · subst hr
      have hsub : stringSupp (G.idx j) ⊆ (Λ.filter fun x => siteDist x (G.center j) ≤ r₀.val) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
        exact Finset.mem_filter.mpr ⟨x'.2, (G.range_bound j x'.1 hx).trans hrange⟩
      exact (SupportedOn.mono hsub (supportedOn_tensorString B (G.idx j))).smul (G.coeff j)
    · exact SupportedOn.zero _
  · intro j r
    dsimp only
    split_ifs with hr
    · subst hr
      have hsub : stringSupp (G.idx j) ⊆ (Λ.filter fun x => siteDist x (G.center j) ≤ R_A) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
        exact Finset.mem_filter.mpr ⟨x'.2, (G.range_bound j x'.1 hx).trans hrange⟩
      have hcard : ((Λ.filter fun x => siteDist x (G.center j) ≤ R_A) ∩ Λ).card ≤
          (2 * R_A + 1) ^ D := by
        exact (Finset.card_le_card Finset.inter_subset_left).trans (card_ball_le Λ (G.center j) R_A)
      have hpow : (d : ℝ) ^ (2 * ((Λ.filter fun x => siteDist x (G.center j) ≤ R_A) ∩ Λ).card) ≤
          (d : ℝ) ^ (2 * (2 * R_A + 1) ^ D) :=
        pow_le_pow_right₀ hd1 (Nat.mul_le_mul_left 2 hcard)
      have hts := (opNorm_tensorString_le_of_subset B hsub).trans hpow
      unfold opNorm at hts ⊢
      rw [norm_smul]
      calc ‖G.coeff j‖ * ‖tensorString B (G.idx j)‖
          ≤ ‖G.coeff j‖ * ((d : ℝ) ^ (2 * (2 * R_A + 1) ^ D)) :=
            mul_le_mul_of_nonneg_left hts (norm_nonneg _)
        _ = ‖G.coeff j‖ * ((d : ℝ) ^ (2 * (2 * R_A + 1) ^ D)) * 1 := by ring
        _ = fieldProfile D d R_A lam * ‖G.coeff j‖ * Real.exp (-(lam * (r₀.val : ℝ))) := by
            have hexp1 : Real.exp (lam * (R_A : ℝ)) * Real.exp (-(lam * (R_A : ℝ))) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            unfold fieldProfile
            dsimp only [r₀]
            rw [← hexp1]
            ring
    · change ‖(0 : Matrix _ _ ℂ)‖ ≤ _
      rw [norm_zero]
      have : 0 ≤ fieldProfile D d R_A lam := by unfold fieldProfile; positivity
      positivity

lemma canonicalField_isHermitian {D d : ℕ} {Λ : Finset (Site D)} {B : SiteBasis d}
    (A : CanonicalField (Λ := Λ) B) : A.toMatrix.IsHermitian := by
  unfold CanonicalField.toMatrix
  have h1 : (((A.scalar : ℝ) : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ)).IsHermitian := by
    change (((A.scalar : ℝ) : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ))ᴴ = _
    simp
  refine h1.add (isHermitian_finset_sum _ _ fun j _ => ?_)
  change ((((A.coeff j : ℝ) : ℂ) • tensorString B (A.idx j)))ᴴ = _
  rw [conjTranspose_smul, (tensorString_isHermitian B (A.idx j)).eq]
  simp

def CanonicalField.toComplex {D d : ℕ} {Λ : Finset (Site D)} {B : SiteBasis d}
    (A : CanonicalField (Λ := Λ) B) : ComplexCanonicalField (Λ := Λ) B where
  scalar := ((A.scalar : ℝ) : ℂ)
  numStrings := A.numStrings
  idx := A.idx
  idx_inj := A.idx_inj
  idx_nonid := A.idx_nonid
  coeff := fun j => ((A.coeff j : ℝ) : ℂ)
  center := A.center
  center_mem := A.center_mem
  maxRange := A.maxRange
  maxCoeff := A.maxCoeff
  range_bound := A.range_bound
  coeff_bound := fun j => by simpa [Complex.norm_real] using A.coeff_bound j

lemma CanonicalField.toComplex_toMatrix {D d : ℕ} {Λ : Finset (Site D)} {B : SiteBasis d}
    (A : CanonicalField (Λ := Λ) B) : A.toComplex.toMatrix = A.toMatrix := rfl

theorem canonicalField_allShells {D d R_A : ℕ} {Λ : Finset (Site D)}
    {B : SiteBasis d} (A : CanonicalField (Λ := Λ) B)
    (hrange : A.maxRange ≤ R_A) :
    HasAllShellWeights A.center (fun j => |A.coeff j|) (fieldProfile D d R_A)
      (A.toMatrix - ((A.scalar : ℝ) : ℂ) • 1) := by
  have h := complexCanonicalField_allShells (R_A := R_A) A.toComplex hrange
  have hw : (fun j => ‖A.toComplex.coeff j‖) = fun j => |A.coeff j| := by
    funext j; simp [CanonicalField.toComplex]
  rwa [hw, CanonicalField.toComplex_toMatrix] at h

lemma armCanonicalField_isHermitian {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) : A.toMatrix.IsHermitian :=
  isHermitian_finset_sum _ _ fun i _ => canonicalField_isHermitian (A.arm i)

lemma armCanonicalField_arm_supportedOn {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (i : Fin p) :
    SupportedOn (geom.K i) (A.arm i).toMatrix := by
  unfold CanonicalField.toMatrix
  refine ((SupportedOn.one (geom.K i)).smul _).add (SupportedOn.sum _ _ _ fun j _ => ?_)
  exact (SupportedOn.mono (A.arm_supp i j) (supportedOn_tensorString B ((A.arm i).idx j))).smul _

lemma commute_armCanonicalField_arms {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (i k : Fin p) :
    Commute (A.arm i).toMatrix (A.arm k).toMatrix := by
  by_cases hik : i = k
  · subst hik; exact Commute.refl _
  · unfold Commute SemiconjBy
    have hdisj : Disjoint (geom.K i) (geom.K k) :=
      (geom.Uplus_disj hik).mono
        ((geom.K_sub i).trans (geom.U_sub_plus i))
        ((geom.K_sub k).trans (geom.U_sub_plus k))
    exact SupportedOn.commute_of_disjoint
      (armCanonicalField_arm_supportedOn A i) (armCanonicalField_arm_supportedOn A k) hdisj

lemma commute_choice_toMatrix {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (choice : Unit ⊕ Fin p) :
    Commute
      (match choice with
       | Sum.inl () => A.toMatrix
       | Sum.inr i => (A.arm i).toMatrix)
      A.toMatrix := by
  cases choice with
  | inl u => cases u; exact Commute.refl _
  | inr i =>
    unfold ArmCanonicalField.toMatrix
    exact Commute.sum_right _ _ _ fun k _ => commute_armCanonicalField_arms A i k

/-- Total index type for all strings across the `p` arms of an `ArmCanonicalField`. -/
abbrev ArmFieldIdx {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) : Type :=
  Σ i : Fin p, Fin (A.arm i).numStrings

def ArmCanonicalField.totScalar {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) : ℝ :=
  ∑ i : Fin p, (A.arm i).scalar

def ArmCanonicalField.totCenter {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (q : ArmFieldIdx A) : Site D :=
  (A.arm q.1).center q.2

def ArmCanonicalField.totWeight {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (q : ArmFieldIdx A) : ℝ :=
  |(A.arm q.1).coeff q.2|

lemma ArmCanonicalField.sum_totWeight {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) :
    ∑ q : ArmFieldIdx A, A.totWeight q = A.normU := by
  rw [Fintype.sum_sigma]
  rfl

lemma ArmCanonicalField.sum_totWeight_sq {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) :
    ∑ q : ArmFieldIdx A, (A.totWeight q) ^ 2 = A.normV := by
  rw [Fintype.sum_sigma]
  unfold ArmCanonicalField.normV CanonicalField.normV ArmCanonicalField.totWeight
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq_abs _

lemma ArmCanonicalField.totCenter_mem_K {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (q : ArmFieldIdx A) :
    A.totCenter q ∈ geom.K q.1 :=
  A.arm_supp q.1 q.2 ((A.arm q.1).center_mem q.2)

lemma ArmCanonicalField.totLevel_bound {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (x : Site D) (rad : ℕ) :
    (Finset.univ.filter fun q : ArmFieldIdx A => siteDist x (A.totCenter q) = rad).card ≤
      p * L_max := by
  have hcard : (Finset.univ.filter fun q : ArmFieldIdx A =>
      siteDist x (A.totCenter q) = rad).card =
      ∑ i : Fin p,
        (Finset.univ.filter fun j : Fin (A.arm i).numStrings =>
          siteDist x ((A.arm i).center j) = rad).card := by
    let S : Finset (ArmFieldIdx A) :=
      Finset.univ.sigma fun i : Fin p =>
        Finset.univ.filter fun j : Fin (A.arm i).numStrings =>
          siteDist x ((A.arm i).center j) = rad
    have heq : (Finset.univ.filter fun q : ArmFieldIdx A =>
        siteDist x (A.totCenter q) = rad) = S := by
      ext q
      rcases q with ⟨i, j⟩
      rw [Finset.mem_filter]
      simp only [S, ArmCanonicalField.totCenter, Finset.mem_univ, true_and, Finset.mem_sigma,
        Finset.mem_filter]
    rw [heq, Finset.card_sigma]
  rw [hcard]
  calc ∑ i : Fin p,
        (Finset.univ.filter fun j : Fin (A.arm i).numStrings =>
          siteDist x ((A.arm i).center j) = rad).card
      ≤ ∑ _i : Fin p, L_max := Finset.sum_le_sum fun i _ => A.arm_level i x rad
    _ = p * L_max := by simp

theorem armCanonicalField_allShells {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) :
    HasAllShellWeights A.totCenter A.totWeight (fieldProfile D d R_A)
      (A.toMatrix - ((A.totScalar : ℝ) : ℂ) • 1) := by
  intro lam _hlam
  have hd2 := B.hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  let r₀ : Fin (R_A + 1) := ⟨R_A, Nat.lt_succ_self R_A⟩
  refine ⟨R_A, fun q r =>
      if r = r₀ then (((A.arm q.1).coeff q.2 : ℝ) : ℂ) • tensorString B ((A.arm q.1).idx q.2)
      else 0,
    ?_, ?_, ?_⟩
  · unfold ArmCanonicalField.toMatrix CanonicalField.toMatrix ArmCanonicalField.totScalar
    rw [Finset.sum_add_distrib, Complex.ofReal_sum, ← Finset.sum_smul, add_sub_cancel_left,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q r
    dsimp only
    split_ifs with hr
    · subst hr
      have hsub : stringSupp ((A.arm q.1).idx q.2) ⊆
          (Λ.filter fun x => siteDist x (A.totCenter q) ≤ r₀.val) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨x'.2, ((A.arm q.1).range_bound q.2 x'.1 hx).trans (A.arm_range q.1)⟩
      exact (SupportedOn.mono hsub (supportedOn_tensorString B ((A.arm q.1).idx q.2))).smul _
    · exact SupportedOn.zero _
  · intro q r
    dsimp only
    split_ifs with hr
    · subst hr
      have hsub : stringSupp ((A.arm q.1).idx q.2) ⊆
          (Λ.filter fun x => siteDist x (A.totCenter q) ≤ R_A) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨x'.2, ((A.arm q.1).range_bound q.2 x'.1 hx).trans (A.arm_range q.1)⟩
      have hcard : ((Λ.filter fun x => siteDist x (A.totCenter q) ≤ R_A) ∩ Λ).card ≤
          (2 * R_A + 1) ^ D :=
        (Finset.card_le_card Finset.inter_subset_left).trans (card_ball_le Λ (A.totCenter q) R_A)
      have hpow : (d : ℝ) ^ (2 * ((Λ.filter fun x => siteDist x (A.totCenter q) ≤ R_A) ∩ Λ).card) ≤
          (d : ℝ) ^ (2 * (2 * R_A + 1) ^ D) :=
        pow_le_pow_right₀ hd1 (Nat.mul_le_mul_left 2 hcard)
      have hts := (opNorm_tensorString_le_of_subset B hsub).trans hpow
      unfold opNorm at hts ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc |(A.arm q.1).coeff q.2| * ‖tensorString B ((A.arm q.1).idx q.2)‖
          ≤ |(A.arm q.1).coeff q.2| * ((d : ℝ) ^ (2 * (2 * R_A + 1) ^ D)) :=
            mul_le_mul_of_nonneg_left hts (abs_nonneg _)
        _ = |(A.arm q.1).coeff q.2| * ((d : ℝ) ^ (2 * (2 * R_A + 1) ^ D)) * 1 := by ring
        _ = fieldProfile D d R_A lam * A.totWeight q * Real.exp (-(lam * (r₀.val : ℝ))) := by
            have hexp1 : Real.exp (lam * (R_A : ℝ)) * Real.exp (-(lam * (R_A : ℝ))) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            unfold fieldProfile ArmCanonicalField.totWeight
            dsimp only [r₀]
            rw [← hexp1]
            ring
    · change ‖(0 : Matrix _ _ ℂ)‖ ≤ _
      rw [norm_zero]
      have : 0 ≤ fieldProfile D d R_A lam := by unfold fieldProfile; positivity
      have : 0 ≤ A.totWeight q := abs_nonneg _
      positivity

lemma mult_le_of_level_bound {D : ℕ} {J : Type*} [Fintype J] {centers : J → Site D} {L : ℕ}
    (hlev : ∀ (x : Site D) (rad : ℕ),
      (Finset.univ.filter fun j : J => siteDist x (centers j) = rad).card ≤ L)
    (x : Site D) :
    (Finset.univ.filter fun j : J => centers j = x).card ≤ L := by
  have h0 := hlev x 0
  refine (Finset.card_le_card fun j hj => ?_).trans h0
  have heq : centers j = x := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [heq, siteDist_self]⟩

/-! ### `IsAdmissibleLineEvol` combinators -/

lemma IsAdmissibleLineEvol.mono {D d p : ℕ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {m₁ m₂ L₁ L₂ : ℕ} {prof₁ prof₂ : ℝ → ℝ} {J₁ J₂ : ℝ}
    (hm : m₁ ≤ m₂) (hL : L₁ ≤ L₂)
    (hprof : ∀ lam, 0 < lam → prof₁ lam ≤ prof₂ lam) (hJ : J₁ ≤ J₂)
    {M : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hM : IsAdmissibleLineEvol geom m₁ L₁ prof₁ J₁ M) :
    IsAdmissibleLineEvol geom m₂ L₂ prof₂ J₂ M := by
  rcases hM with ⟨m, hm_le, gens, hgens, rfl⟩
  refine ⟨m, hm_le.trans hm, gens, fun r => ?_, rfl⟩
  rcases hgens r with ⟨a, J, hfin, centers, weights, hK, hlev, hw, hsh⟩
  refine ⟨a, J, hfin, centers, weights, hK,
    fun x rad => (hlev x rad).trans hL,
    fun j => ⟨(hw j).1, (hw j).2.trans hJ⟩,
    fun lam hlam => @HasShellWeights.mono_const _ _ _ _ hfin _ _
      (fun j => (hw j).1) _ _ _ (hprof lam hlam) _ (hsh lam hlam)⟩

lemma IsAdmissibleLineEvol.one {D d p m_max L_max : ℕ} {Λ : Finset (Site D)}
    (geom : ArmGeometry Λ p) (genProfile : ℝ → ℝ) (J_max : ℝ) :
    IsAdmissibleLineEvol (d := d) geom m_max L_max genProfile J_max 1 := by
  refine ⟨0, Nat.zero_le _, Fin.elim0, fun r => Fin.elim0 r, ?_⟩
  simp

lemma IsAdmissibleLineEvol.mul {D d p : ℕ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {m₁ m₂ L_max : ℕ} {genProfile : ℝ → ℝ} {J_max : ℝ}
    {M₁ M₂ : Matrix (Config Λ d) (Config Λ d) ℂ}
    (h₁ : IsAdmissibleLineEvol geom m₁ L_max genProfile J_max M₁)
    (h₂ : IsAdmissibleLineEvol geom m₂ L_max genProfile J_max M₂) :
    IsAdmissibleLineEvol geom (m₁ + m₂) L_max genProfile J_max (M₁ * M₂) := by
  rcases h₁ with ⟨k₁, hk₁, g₁, hg₁, rfl⟩
  rcases h₂ with ⟨k₂, hk₂, g₂, hg₂, rfl⟩
  let g : Fin (k₁ + k₂) → Matrix (Config Λ d) (Config Λ d) ℂ := fun r =>
    if h : r.val < k₁ then g₁ ⟨r.val, h⟩ else g₂ ⟨r.val - k₁, by omega⟩
  refine ⟨k₁ + k₂, Nat.add_le_add hk₁ hk₂, g, ?_, ?_⟩
  · intro r
    dsimp only [g]
    split_ifs with h
    · exact hg₁ ⟨r.val, h⟩
    · exact hg₂ ⟨r.val - k₁, by omega⟩
  · have hlist : (List.ofFn fun r : Fin (k₁ + k₂) => NormedSpace.exp (g r)) =
        (List.ofFn fun i : Fin k₁ => NormedSpace.exp (g₁ i)) ++
        (List.ofFn fun j : Fin k₂ => NormedSpace.exp (g₂ j)) := by
      refine List.ext_getElem (by simp) fun n hn₁ hn₂ => ?_
      simp only [List.getElem_ofFn, g]
      by_cases hnk : n < k₁
      · rw [List.getElem_append_left (by simpa using hnk), List.getElem_ofFn]
        split_ifs; rfl
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        split_ifs
        congr 2; simp
    rw [hlist, List.prod_append]

lemma list_ofFn_exp_mul_rev_neg {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ (m : ℕ) (gens : Fin m → Matrix n n ℂ),
      (List.ofFn fun r : Fin m => NormedSpace.exp (gens r)).prod *
        (List.ofFn fun r : Fin m => NormedSpace.exp (-gens (Fin.rev r))).prod = 1 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro gens
    have h1 : (List.ofFn fun r : Fin (m + 1) => NormedSpace.exp (gens r)) =
        NormedSpace.exp (gens 0) ::
          (List.ofFn fun r : Fin m => NormedSpace.exp (gens r.succ)) :=
      List.ofFn_succ
    have h2 : (List.ofFn fun r : Fin (m + 1) => NormedSpace.exp (-gens (Fin.rev r))) =
        (List.ofFn fun r : Fin m => NormedSpace.exp (-gens r.rev.succ)) ++
          [NormedSpace.exp (-gens 0)] := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
      simp only [List.getElem_ofFn]
      by_cases hkm : k < m
      · rw [List.getElem_append_left (by simpa using hkm), List.getElem_ofFn]
        have hrev : (⟨k, by simpa using hk₁⟩ : Fin (m + 1)).rev =
            (⟨k, hkm⟩ : Fin m).rev.succ := by
          ext; simp [Fin.rev]; omega
        rw [hrev]
      · have hkeq : k = m := by simp at hk₁; omega
        subst k
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
        have hrev0 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).rev = 0 := by
          ext; simp [Fin.rev]
        rw [hrev0]
    rw [h1, h2, List.prod_cons, List.prod_append, List.prod_singleton]
    have hih := ih (fun r : Fin m => gens r.succ)
    have hexp_cancel : NormedSpace.exp (gens 0) * NormedSpace.exp (-gens 0) = 1 := by
      have hcomm : Commute (gens 0) (-gens 0) := (Commute.refl _).neg_right
      rw [← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel, NormedSpace.exp_zero]
    calc (NormedSpace.exp (gens 0) * (List.ofFn fun r : Fin m => NormedSpace.exp (gens r.succ)).prod) *
          ((List.ofFn fun r : Fin m => NormedSpace.exp (-gens (Fin.rev r).succ)).prod *
            NormedSpace.exp (-gens 0))
        = NormedSpace.exp (gens 0) *
            ((List.ofFn fun r : Fin m => NormedSpace.exp (gens r.succ)).prod *
              (List.ofFn fun r : Fin m => NormedSpace.exp (-gens (Fin.rev r).succ)).prod) *
            NormedSpace.exp (-gens 0) := by
          simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp (gens 0) * 1 * NormedSpace.exp (-gens 0) := by rw [hih]
      _ = 1 := by rw [Matrix.mul_one, hexp_cancel]

theorem IsAdmissibleLineEvol.isUnit_and_inv {D d p : ℕ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {m_max L_max : ℕ} {genProfile : ℝ → ℝ} {J_max : ℝ}
    (hprof : ∀ lam, 0 < lam → 0 ≤ genProfile lam)
    {M : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hM : IsAdmissibleLineEvol geom m_max L_max genProfile J_max M) :
    IsUnit M ∧ IsAdmissibleLineEvol geom m_max L_max genProfile J_max M⁻¹ := by
  rcases hM with ⟨m, hm_le, gens, hgens, rfl⟩
  let M_prod := (List.ofFn fun r : Fin m => NormedSpace.exp (gens r)).prod
  let M_inv := (List.ofFn fun r : Fin m => NormedSpace.exp (-gens (Fin.rev r))).prod
  have hmul : M_prod * M_inv = 1 := list_ofFn_exp_mul_rev_neg m gens
  have hmul_rev : M_inv * M_prod = 1 := by
    simpa [M_inv, M_prod, Fin.rev_rev] using
      list_ofFn_exp_mul_rev_neg m (fun r => -gens (Fin.rev r))
  let uM : (Matrix (Config Λ d) (Config Λ d) ℂ)ˣ :=
    ⟨M_prod, M_inv, hmul, hmul_rev⟩
  have hunit : IsUnit M_prod := uM.isUnit
  have hinv_eq : M_prod⁻¹ = M_inv := Matrix.inv_eq_right_inv hmul
  refine ⟨hunit, m, hm_le, fun r => -gens (Fin.rev r), ?_, hinv_eq⟩
  intro r
  rcases hgens (Fin.rev r) with ⟨a, J, hfin, centers, weights, hK, hlev, hw, hsh⟩
  refine ⟨-a, J, hfin, centers, weights, hK, hlev, hw, fun lam hlam => ?_⟩
  have hneg_eq : -gens (Fin.rev r) - (-a) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) =
      (-1 : ℂ) • (gens (Fin.rev r) - a • 1) := by
    simp [sub_eq_add_neg]
  rw [hneg_eq]
  have hsm := @HasShellWeights.smul _ _ _ _ hfin _ _ (fun j => (hw j).1) _ 1 _
    (hprof lam hlam) (-1 : ℂ) (by simp) _ (hsh lam hlam)
  rwa [one_mul] at hsm

lemma list_ofFn_exp_conjTranspose_mul_neg {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ (m : ℕ) (gens : Fin m → Matrix n n ℂ),
      ((List.ofFn fun r : Fin m => NormedSpace.exp (gens r)).prod)ᴴ *
        (List.ofFn fun r : Fin m => NormedSpace.exp (-(gens r)ᴴ)).prod = 1 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro gens
    have h1 : (List.ofFn fun r : Fin (m + 1) => NormedSpace.exp (gens r)) =
        NormedSpace.exp (gens 0) ::
          (List.ofFn fun r : Fin m => NormedSpace.exp (gens r.succ)) :=
      List.ofFn_succ
    have h2 : (List.ofFn fun r : Fin (m + 1) => NormedSpace.exp (-(gens r)ᴴ)) =
        NormedSpace.exp (-(gens 0)ᴴ) ::
          (List.ofFn fun r : Fin m => NormedSpace.exp (-(gens r.succ)ᴴ)) :=
      List.ofFn_succ
    rw [h1, h2, List.prod_cons, List.prod_cons, conjTranspose_mul, ← Matrix.exp_conjTranspose]
    have hexp_cancel : NormedSpace.exp (gens 0)ᴴ * NormedSpace.exp (-(gens 0)ᴴ) = 1 := by
      have hc : Commute (gens 0)ᴴ (-(gens 0)ᴴ) := (Commute.refl _).neg_right
      rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
    calc ((List.ofFn fun r : Fin m => NormedSpace.exp (gens r.succ)).prodᴴ *
            NormedSpace.exp (gens 0)ᴴ) *
          (NormedSpace.exp (-(gens 0)ᴴ) *
            (List.ofFn fun r : Fin m => NormedSpace.exp (-(gens r.succ)ᴴ)).prod)
        = (List.ofFn fun r : Fin m => NormedSpace.exp (gens r.succ)).prodᴴ *
            (NormedSpace.exp (gens 0)ᴴ * NormedSpace.exp (-(gens 0)ᴴ)) *
            (List.ofFn fun r : Fin m => NormedSpace.exp (-(gens r.succ)ᴴ)).prod := by
          simp only [Matrix.mul_assoc]
      _ = (List.ofFn fun r : Fin m => NormedSpace.exp (gens r.succ)).prodᴴ *
            (List.ofFn fun r : Fin m => NormedSpace.exp (-(gens r.succ)ᴴ)).prod := by
          rw [hexp_cancel, Matrix.mul_one]
      _ = 1 := ih (fun r => gens r.succ)

theorem IsAdmissibleLineEvol.isUnit_conjTranspose_and_inv {D d p : ℕ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {m_max L_max : ℕ} {genProfile : ℝ → ℝ} {J_max : ℝ}
    (hprof : ∀ lam, 0 < lam → 0 ≤ genProfile lam)
    {M : Matrix (Config Λ d) (Config Λ d) ℂ}
    (hM : IsAdmissibleLineEvol geom m_max L_max genProfile J_max M) :
    IsUnit Mᴴ ∧ IsAdmissibleLineEvol geom m_max L_max genProfile J_max (Mᴴ)⁻¹ := by
  rcases hM with ⟨m, hm_le, gens, hgens, rfl⟩
  let M_prod := (List.ofFn fun r : Fin m => NormedSpace.exp (gens r)).prod
  let M_hinv := (List.ofFn fun r : Fin m => NormedSpace.exp (-(gens r)ᴴ)).prod
  have hmul : M_prodᴴ * M_hinv = 1 := list_ofFn_exp_conjTranspose_mul_neg m gens
  have hmul_rev : M_hinv * M_prodᴴ = 1 := mul_eq_one_comm.mp hmul
  let uMh : (Matrix (Config Λ d) (Config Λ d) ℂ)ˣ :=
    ⟨M_prodᴴ, M_hinv, hmul, hmul_rev⟩
  have hunit : IsUnit M_prodᴴ := uMh.isUnit
  have hinv_eq : (M_prodᴴ)⁻¹ = M_hinv := Matrix.inv_eq_right_inv hmul
  refine ⟨hunit, m, hm_le, fun r => -(gens r)ᴴ, ?_, hinv_eq⟩
  intro r
  rcases hgens r with ⟨a, J, hfin, centers, weights, hK, hlev, hw, hsh⟩
  refine ⟨-star a, J, hfin, centers, weights, hK, hlev, hw, fun lam hlam => ?_⟩
  have hneg_eq : -(gens r)ᴴ - (-star a) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) =
      (-1 : ℂ) • (gens r - a • 1)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
    simp [sub_eq_add_neg]
  rw [hneg_eq]
  have hct := @HasShellWeights.conjTranspose _ _ _ _ hfin _ _ _ _ _ (hsh lam hlam)
  have hsm := @HasShellWeights.smul _ _ _ _ hfin _ _ (fun j => (hw j).1) _ 1 _
    (hprof lam hlam) (-1 : ℂ) (by simp) _ hct
  rwa [one_mul] at hsm

theorem IsAdmissibleLineEvol.single_exp {D d p L_max : ℕ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {genProfile : ℝ → ℝ} {J_max : ℝ}
    (hprof : ∀ lam, 0 < lam → 0 ≤ genProfile lam)
    {X : Matrix (Config Λ d) (Config Λ d) ℂ} (a : ℂ)
    {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ)
    (hK : ∀ j, ∃ i : Fin p, centers j ∈ geom.K i)
    (hlev : ∀ (x : Site D) (rad : ℕ),
      (Finset.univ.filter fun j : J => siteDist x (centers j) = rad).card ≤ L_max)
    (hw : ∀ j, 0 ≤ weights j ∧ weights j ≤ J_max)
    (hsh : HasAllShellWeights centers weights genProfile (X - a • 1))
    {τ : ℝ} (hτ : |τ| ≤ 1) :
    IsAdmissibleLineEvol geom 1 L_max genProfile J_max
      (NormedSpace.exp (((τ : ℝ) : ℂ) • X)) := by
  refine ⟨1, le_rfl, fun _ => ((τ : ℝ) : ℂ) • X, fun _ => ?_, by simp⟩
  refine ⟨((τ : ℝ) : ℂ) * a, J, inferInstance, centers, weights, hK, hlev, hw, fun lam hlam => ?_⟩
  have hsub : ((τ : ℝ) : ℂ) • X - (((τ : ℝ) : ℂ) * a) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ) =
      ((τ : ℝ) : ℂ) • (X - a • 1) := by
    rw [smul_sub, mul_smul]
  rw [hsub]
  have hsm := (hsh lam hlam).smul (fun j => (hw j).1) (hprof lam hlam) ((τ : ℝ) : ℂ)
    (by simpa [Complex.norm_real] using hτ)
  rwa [one_mul] at hsm

theorem isAdmissibleLineEvol_of_boundedArmGens {D d p R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) {B : SiteBasis d}
    {mF : ℕ} (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B)
    (hgens : ∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) :
    IsAdmissibleLineEvol geom mF L_max (fieldProfile D d R_A) J_A
      ((List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod) := by
  refine ⟨mF, le_rfl, fun r => (Fgens r).toMatrix, fun r => ?_, rfl⟩
  rcases hgens r with ⟨hsupp, hrange, hcoeff, hlev⟩
  refine ⟨(Fgens r).scalar, Fin (Fgens r).numStrings, inferInstance,
    (Fgens r).center, fun j => ‖(Fgens r).coeff j‖, ?_, hlev, ?_,
    complexCanonicalField_allShells (Fgens r) hrange⟩
  · intro j
    rcases hsupp j with ⟨i, hi⟩
    exact ⟨i, hi ((Fgens r).center_mem j)⟩
  · intro j
    exact ⟨norm_nonneg _, ((Fgens r).coeff_bound j).trans hcoeff⟩

theorem isAdmissibleLineEvol_prefix {D d p R_A L_max : ℕ} {J_A : ℝ}
    {Λ : Finset (Site D)} (geom : ArmGeometry Λ p) {B : SiteBasis d}
    {mF : ℕ} (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B)
    (hgens : ∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r))
    (k : ℕ) (hk : k ≤ mF) :
    IsAdmissibleLineEvol geom k L_max (fieldProfile D d R_A) J_A
      ((List.ofFn fun r : Fin k => NormedSpace.exp (Fgens ⟨r.val, r.isLt.trans_le hk⟩).toMatrix).prod) :=
  isAdmissibleLineEvol_of_boundedArmGens geom
    (fun r : Fin k => Fgens ⟨r.val, r.isLt.trans_le hk⟩)
    (fun r => hgens ⟨r.val, r.isLt.trans_le hk⟩)

end MatrixAndLocalityHelpers

section Lemma82

open scoped Matrix.Norms.L2Operator

/-- Exact factorization of Lemma 8.2: with `G = F⁻¹ A_* F`, `L = erf(σ ad_H) G`,
`B = Ω⁻¹ (G - L) Ω`, `J_t = e^{t A / 2} F`, and `Ψ_t = J_t Ω / √Z(t)`,
`e^{s A_*} Ψ_t e^{-s D_*} = [e^{s A_*} J_t e^{-s (G - L)} J_t⁻¹] Ψ_t [e^{s B} e^{-s D_*}]`. -/
theorem lem_8_2_factorization {n : Type*} [Fintype n] [DecidableEq n]
    (A A_star F Ω L D_star : Matrix n n ℂ) (Z_t : ℝ) (_hZ : 0 < Z_t)
    (hF : IsUnit F) (hΩ : IsUnit Ω) (s t : ℝ) :
    let G := F⁻¹ * A_star * F
    let B := Ω⁻¹ * (G - L) * Ω
    let J_t := tiltedJ A F t
    let Ψ_t := (((Real.sqrt Z_t)⁻¹ : ℝ) : ℂ) • (J_t * Ω)
    NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * Ψ_t * NormedSpace.exp (((-s : ℝ) : ℂ) • D_star) =
      (NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * J_t *
        NormedSpace.exp (((-s : ℝ) : ℂ) • (G - L)) * J_t⁻¹) *
      Ψ_t *
      (NormedSpace.exp (((s : ℝ) : ℂ) • B) * NormedSpace.exp (((-s : ℝ) : ℂ) • D_star)) := by
  intro G B J_t Ψ_t
  have hΩdet : IsUnit Ω.det := (Matrix.isUnit_iff_isUnit_det Ω).mp hΩ
  have hΩ_mul_inv : Ω * Ω⁻¹ = 1 := Matrix.mul_nonsing_inv Ω hΩdet
  have hΩ_inv_mul : Ω⁻¹ * Ω = 1 := Matrix.nonsing_inv_mul Ω hΩdet
  have hExpA_unit : IsUnit (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A))) :=
    Matrix.isUnit_exp _
  have hJt_unit : IsUnit J_t := hExpA_unit.mul hF
  have hJt_inv_mul : J_t⁻¹ * J_t = 1 :=
    Matrix.nonsing_inv_mul J_t ((Matrix.isUnit_iff_isUnit_det J_t).mp hJt_unit)
  let uΩ : (Matrix n n ℂ)ˣ :=
    ⟨Ω, Ω⁻¹, hΩ_mul_inv, hΩ_inv_mul⟩
  have hB_eq : ((s : ℝ) : ℂ) • B = (↑(uΩ⁻¹) : Matrix n n ℂ) * (((s : ℝ) : ℂ) • (G - L)) * (↑uΩ : Matrix n n ℂ) := by
    change ((s : ℝ) : ℂ) • (Ω⁻¹ * (G - L) * Ω) = Ω⁻¹ * (((s : ℝ) : ℂ) • (G - L)) * Ω
    simp
  have hexpB : NormedSpace.exp (((s : ℝ) : ℂ) • B) =
      Ω⁻¹ * NormedSpace.exp (((s : ℝ) : ℂ) • (G - L)) * Ω := by
    rw [hB_eq, Matrix.exp_units_conj' uΩ]
    rfl
  have hexp_cancel :
      NormedSpace.exp (((-s : ℝ) : ℂ) • (G - L)) * NormedSpace.exp (((s : ℝ) : ℂ) • (G - L)) = 1 := by
    have hcomm : Commute (((-s : ℝ) : ℂ) • (G - L)) (((s : ℝ) : ℂ) • (G - L)) :=
      (Commute.refl (G - L)).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm]
    have hzero : (((-s : ℝ) : ℂ) • (G - L)) + (((s : ℝ) : ℂ) • (G - L)) = 0 := by
      rw [← add_smul]
      simp
    rw [hzero, NormedSpace.exp_zero]
  rw [hexpB]
  dsimp only [Ψ_t]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * (J_t * Ω) *
        NormedSpace.exp (((-s : ℝ) : ℂ) • D_star)
      = NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * J_t * 1 * Ω *
        NormedSpace.exp (((-s : ℝ) : ℂ) • D_star) := by
          simp [Matrix.mul_assoc]
    _ = NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * J_t *
        (NormedSpace.exp (((-s : ℝ) : ℂ) • (G - L)) * NormedSpace.exp (((s : ℝ) : ℂ) • (G - L))) *
        Ω * NormedSpace.exp (((-s : ℝ) : ℂ) • D_star) := by
          rw [hexp_cancel]
    _ = NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * J_t *
        NormedSpace.exp (((-s : ℝ) : ℂ) • (G - L)) * (J_t⁻¹ * J_t) * (Ω * Ω⁻¹) *
        NormedSpace.exp (((s : ℝ) : ℂ) • (G - L)) * Ω *
        NormedSpace.exp (((-s : ℝ) : ℂ) • D_star) := by
          rw [hJt_inv_mul, hΩ_mul_inv]
          simp [Matrix.mul_assoc]
    _ = (NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * J_t *
          NormedSpace.exp (((-s : ℝ) : ℂ) • (G - L)) * J_t⁻¹) *
        (J_t * Ω) *
        (Ω⁻¹ * NormedSpace.exp (((s : ℝ) : ℂ) • (G - L)) * Ω *
          NormedSpace.exp (((-s : ℝ) : ℂ) • D_star)) := by
          simp [Matrix.mul_assoc]

/-- Helper: `Config Λ d` is always nonempty when `0 < d`. -/
lemma config_nonempty {D d : ℕ} (hd : 0 < d) (Λ : Finset (Site D)) :
    Nonempty (Config Λ d) :=
  ⟨fun _ => ⟨0, hd⟩⟩

/-- Helper: `psdSqrt (gibbsState H)` is invertible for Hermitian `H` on nonempty `n`. -/
lemma isUnit_psdSqrt_gibbsState {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    IsUnit (psdSqrt (gibbsState H)) := by
  have hZ : 0 < gibbsPartition H := gibbsPartition_pos hH
  have hsz : 0 < Real.sqrt (gibbsPartition H) := Real.sqrt_pos.mpr hZ
  rw [psdSqrt_gibbsState_eq hH]
  let Ω_inv : Matrix n n ℂ :=
    ((Real.sqrt (gibbsPartition H) : ℝ) : ℂ) • NormedSpace.exp ((((1 / 2 : ℝ)) : ℂ) • H)
  have hmul : ((((Real.sqrt (gibbsPartition H))⁻¹ : ℝ) : ℂ) •
      NormedSpace.exp ((((-1 / 2 : ℝ)) : ℂ) • H)) * Ω_inv = 1 := by
    dsimp only [Ω_inv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hsz.ne', Complex.ofReal_one, one_smul]
    have hcomm : Commute ((((-1 / 2 : ℝ)) : ℂ) • H) ((((1 / 2 : ℝ)) : ℂ) • H) :=
      (Commute.refl H).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    have : (((-1 / 2 : ℝ)) : ℂ) + (((1 / 2 : ℝ)) : ℂ) = 0 := by push_cast; ring
    rw [this, zero_smul, NormedSpace.exp_zero]
  have hmul' : Ω_inv * ((((Real.sqrt (gibbsPartition H))⁻¹ : ℝ) : ℂ) •
      NormedSpace.exp ((((-1 / 2 : ℝ)) : ℂ) • H)) = 1 := by
    dsimp only [Ω_inv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hsz.ne', Complex.ofReal_one, one_smul]
    have hcomm : Commute ((((1 / 2 : ℝ)) : ℂ) • H) ((((-1 / 2 : ℝ)) : ℂ) • H) :=
      (Commute.refl H).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    have : (((1 / 2 : ℝ)) : ℂ) + (((-1 / 2 : ℝ)) : ℂ) = 0 := by push_cast; ring
    rw [this, zero_smul, NormedSpace.exp_zero]
  exact (⟨_, Ω_inv, hmul, hmul'⟩ : (Matrix n n ℂ)ˣ).isUnit

/-- Helper: `0 < (Mᴴ * M).trace.re` for any invertible matrix `M` on nonempty `n`. -/
lemma trace_conjTranspose_mul_self_pos_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℂ} (hM : IsUnit M) :
    0 < (Mᴴ * M).trace.re := by
  have hnn := trace_conjTranspose_mul_self_nonneg M
  refine lt_of_le_of_ne hnn fun heq => ?_
  have hsum0 : ∑ i : n, ∑ j : n, ‖M i j‖ ^ 2 = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_sum]; exact heq.symm
  have hall0 : ∀ i j : n, M i j = 0 := by
    intro i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      Finset.sum_nonneg fun j' _ => sq_nonneg ‖M i' j'‖).mp hsum0 i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg ‖M i j'‖).mp hi j
      (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  have hM0 : M = 0 := Matrix.ext hall0
  have hmul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  rw [hM0, Matrix.zero_mul] at hmul
  rcases ‹Nonempty n› with ⟨i₀⟩
  have h01 : (0 : ℂ) = 1 := by
    simpa using congrFun (congrFun hmul i₀) i₀
  exact zero_ne_one h01

/-- Bilateral 1D Banach-space Mean Value Theorem on `[-|τ|, |τ|]`:
if `HasDerivAt φ (φ' u) u` for all `u` and `opNorm (φ' u) ≤ K` whenever `|u| ≤ |τ|`,
then `opNorm (φ τ - φ 0) ≤ K * |τ|`. -/
lemma opNorm_sub_zero_le_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {φ φ' : ℝ → Matrix n n ℂ} {K : ℝ} (τ : ℝ)
    (hderiv : ∀ u : ℝ, HasDerivAt φ (φ' u) u)
    (hbd : ∀ u : ℝ, |u| ≤ |τ| → opNorm (φ' u) ≤ K) :
    opNorm (φ τ - φ 0) ≤ K * |τ| := by
  let s : Set ℝ := Set.Icc (-|τ|) |τ|
  have h0 : (0 : ℝ) ∈ s := ⟨neg_nonpos.mpr (abs_nonneg τ), abs_nonneg τ⟩
  have hτ : τ ∈ s := ⟨neg_abs_le τ, le_abs_self τ⟩
  have hmvt := (convex_Icc (-|τ|) |τ|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (G := Matrix n n ℂ)
    (fun u _ => (hderiv u).hasDerivWithinAt)
    (fun u hu => hbd u (abs_le.mpr hu))
    h0 hτ
  simpa [opNorm, Real.norm_eq_abs] using hmvt

/-- Derivative of `u ↦ e^{u Z} X e^{-u Z}` is `Z * (e^{u Z} X e^{-u Z}) - (e^{u Z} X e^{-u Z}) * Z`. -/
lemma hasDerivAt_exp_conj {n : Type*} [Fintype n] [DecidableEq n]
    (Z X : Matrix n n ℂ) (u : ℝ) :
    HasDerivAt (fun s : ℝ =>
      NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z))
      (Z * (NormedSpace.exp (((u : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-u : ℝ) : ℂ) • Z)) -
        (NormedSpace.exp (((u : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-u : ℝ) : ℂ) • Z)) * Z)
      u := by
  have heq1 : (fun s : ℝ => NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X) =
      fun s : ℝ => NormedSpace.exp (s • Z) * X := by
    funext s; simp
  have heq2 : (fun s : ℝ => NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) =
      fun s : ℝ => NormedSpace.exp (s • (-Z)) := by
    funext s; congr 1; ext i j; simp
  have hd1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X)
      ((Z * NormedSpace.exp (((u : ℝ) : ℂ) • Z)) * X) u := by
    rw [heq1]
    simpa using (hasDerivAt_exp_smul_const' Z u).mul_const X
  have hd2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (((-s : ℝ) : ℂ) • Z))
      (NormedSpace.exp (((-u : ℝ) : ℂ) • Z) * (-Z)) u := by
    rw [heq2]
    refine (hasDerivAt_exp_smul_const (-Z) u).congr_deriv ?_
    have hu_eq : u • (-Z) = ((-u : ℝ) : ℂ) • Z := by ext i j; simp
    rw [hu_eq]
  refine (hd1.fun_mul hd2).congr_deriv ?_
  simp only [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]

/-- Master ODE log-Frobenius-norm inequality for Lemma 8.2 (unified for `D_star` and `D_loc`). -/
theorem hsNorm_mul_tiltedPsi_ode_bound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A A_star F Ω L D_mat : Matrix n n ℂ) (t : ℝ)
    (hA : A.IsHermitian)
    (hZ : 0 < tiltedZ (F * (Ω * Ωᴴ) * Fᴴ) A t)
    (hF : IsUnit F) (hΩ : IsUnit Ω)
    (hcomm : Commute A_star A)
    {α₁ α₂ β₂ : ℝ} (_hα₁ : 0 ≤ α₁) (_hα₂ : 0 ≤ α₂) (_hβ₂ : 0 ≤ β₂)
    (hleft : ∀ τ : ℝ, |τ| ≤ 1 →
      opNorm (hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) *
        tiltedJ A F t * L * (tiltedJ A F t)⁻¹ *
        NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star))) ≤ α₁)
    (hright : ∀ τ : ℝ, |τ| ≤ 1 →
      opNorm (hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • D_mat) *
        ((Ω⁻¹ * ((F⁻¹ * A_star * F) - L) * Ω) - D_mat) *
        NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat))) ≤ α₂ + 2 * β₂ * |τ|) :
    ∀ s : ℝ, |s| ≤ 1 →
      hsNorm (NormedSpace.exp (((s : ℝ) : ℂ) • A_star) *
        tiltedPsi (F * (Ω * Ωᴴ) * Fᴴ) A F Ω t *
        NormedSpace.exp (((-s : ℝ) : ℂ) • D_mat)) ≤
        Real.exp ((α₁ + α₂) * |s| + β₂ * s ^ 2) := by
  let ρ₀ := F * (Ω * Ωᴴ) * Fᴴ
  let Ψ_t := tiltedPsi ρ₀ A F Ω t
  let J_t := tiltedJ A F t
  let G := F⁻¹ * A_star * F
  let B_op := Ω⁻¹ * (G - L) * Ω
  let Φ : ℝ → Matrix n n ℂ := fun τ =>
    NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * Ψ_t *
      NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat)
  let K₁ : ℝ → Matrix n n ℂ := fun τ =>
    NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * J_t * L * J_t⁻¹ *
      NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star)
  let K₂ : ℝ → Matrix n n ℂ := fun τ =>
    NormedSpace.exp (((τ : ℝ) : ℂ) • D_mat) * (B_op - D_mat) *
      NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat)
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hF_mul_inv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F hFdet
  have hΩdet : IsUnit Ω.det := (Matrix.isUnit_iff_isUnit_det Ω).mp hΩ
  have hΩ_mul_inv : Ω * Ω⁻¹ = 1 := Matrix.mul_nonsing_inv Ω hΩdet
  have hJt_unit : IsUnit J_t := (Matrix.isUnit_exp _).mul hF
  have hJt_det : IsUnit J_t.det := (Matrix.isUnit_iff_isUnit_det J_t).mp hJt_unit
  have hJt_inv_mul : J_t⁻¹ * J_t = 1 := Matrix.nonsing_inv_mul J_t hJt_det
  have hJt_mul_inv : J_t * J_t⁻¹ = 1 := Matrix.mul_nonsing_inv J_t hJt_det
  have hJtG : J_t * G * J_t⁻¹ = A_star := by
    have hFG : F * G = A_star * F := by
      dsimp only [G]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hF_mul_inv, Matrix.one_mul]
    have hexp_comm : Commute A_star (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A))) :=
      (hcomm.smul_right _).exp_right
    calc J_t * G * J_t⁻¹
        = (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * (F * G)) * J_t⁻¹ := by
          dsimp only [J_t, tiltedJ]; simp only [Matrix.mul_assoc]
      _ = (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A)) * A_star) * F * J_t⁻¹ := by
          rw [hFG]; simp only [Matrix.mul_assoc]
      _ = A_star * (J_t * J_t⁻¹) := by
          rw [← hexp_comm.eq]; dsimp only [J_t, tiltedJ]; simp only [Matrix.mul_assoc]
      _ = A_star := by rw [hJt_mul_inv, Matrix.mul_one]
  have hΨB : Ψ_t * B_op = (A_star - J_t * L * J_t⁻¹) * Ψ_t := by
    dsimp only [Ψ_t, tiltedPsi, B_op]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc (J_t * Ω) * (Ω⁻¹ * (G - L) * Ω)
        = J_t * (Ω * Ω⁻¹) * (G - L) * (J_t⁻¹ * J_t) * Ω := by
          rw [hJt_inv_mul]; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = (J_t * (G - L) * J_t⁻¹) * (J_t * Ω) := by
          rw [hΩ_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (A_star - J_t * L * J_t⁻¹) * (J_t * Ω) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hJtG]
  have hdrift_eq : ∀ τ : ℝ,
      A_star * Φ τ - Φ τ * D_mat = K₁ τ * Φ τ + Φ τ * K₂ τ := by
    intro τ
    have hexpA_cancel : NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star) *
        NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) = 1 := by
      have hc : Commute (((-τ : ℝ) : ℂ) • A_star) (((τ : ℝ) : ℂ) • A_star) :=
        (Commute.refl A_star).smul_left _ |>.smul_right _
      rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
      have : ((-τ : ℝ) : ℂ) + ((τ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [this, zero_smul, NormedSpace.exp_zero]
    have hexpD_cancel : NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) *
        NormedSpace.exp (((τ : ℝ) : ℂ) • D_mat) = 1 := by
      have hc : Commute (((-τ : ℝ) : ℂ) • D_mat) (((τ : ℝ) : ℂ) • D_mat) :=
        (Commute.refl D_mat).smul_left _ |>.smul_right _
      rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
      have : ((-τ : ℝ) : ℂ) + ((τ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [this, zero_smul, NormedSpace.exp_zero]
    have hexpA_comm : NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * A_star =
        A_star * NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) :=
      ((Commute.refl A_star).smul_right (((τ : ℝ) : ℂ))).exp_right.eq.symm
    have hK₁Φ : K₁ τ * Φ τ =
        NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * (J_t * L * J_t⁻¹) * Ψ_t *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) := by
      dsimp only [K₁, Φ]
      calc (NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * J_t * L * J_t⁻¹ *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star)) *
            (NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * Ψ_t *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat))
          = NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * (J_t * L * J_t⁻¹) *
              (NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star) *
                NormedSpace.exp (((τ : ℝ) : ℂ) • A_star)) *
              Ψ_t * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hexpA_cancel, Matrix.mul_one]
    have hΦK₂ : Φ τ * K₂ τ =
        A_star * Φ τ - K₁ τ * Φ τ - Φ τ * D_mat := by
      have hexpD_comm : D_mat * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) =
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) * D_mat :=
        ((Commute.refl D_mat).smul_right _).exp_right.eq
      dsimp only [Φ, K₂]
      calc (NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * Ψ_t *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat)) *
            (NormedSpace.exp (((τ : ℝ) : ℂ) • D_mat) * (B_op - D_mat) *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat))
          = NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * Ψ_t *
              (NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) *
                NormedSpace.exp (((τ : ℝ) : ℂ) • D_mat)) *
              (B_op - D_mat) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) := by
            simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * (Ψ_t * B_op) *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) -
            (NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * Ψ_t *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat)) * D_mat := by
            rw [hexpD_cancel, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
            simp only [Matrix.mul_assoc, hexpD_comm]
        _ = (NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * A_star) * Ψ_t *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) -
            NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) * (J_t * L * J_t⁻¹) * Ψ_t *
              NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) -
            Φ τ * D_mat := by
            rw [hΨB, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
            dsimp only [Φ]
            simp only [Matrix.mul_assoc]
        _ = A_star * Φ τ - K₁ τ * Φ τ - Φ τ * D_mat := by
            rw [hexpA_comm, ← hK₁Φ]
            dsimp only [Φ]
            simp only [Matrix.mul_assoc]
    rw [hΦK₂]
    abel
  have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ (K₁ τ * Φ τ + Φ τ * K₂ τ) τ := by
    intro τ
    have heq1 : (fun s : ℝ => NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * Ψ_t) =
        fun s : ℝ => NormedSpace.exp (s • A_star) * Ψ_t := by
      funext s; simp
    have heq2 : (fun s : ℝ => NormedSpace.exp (((-s : ℝ) : ℂ) • D_mat)) =
        fun s : ℝ => NormedSpace.exp (s • (-D_mat)) := by
      funext s; congr 1; ext i j; simp
    have hd1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * Ψ_t)
        ((A_star * NormedSpace.exp (((τ : ℝ) : ℂ) • A_star)) * Ψ_t) τ := by
      rw [heq1]
      simpa using (hasDerivAt_exp_smul_const' A_star τ).mul_const Ψ_t
    have hd2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (((-s : ℝ) : ℂ) • D_mat))
        (NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat) * (-D_mat)) τ := by
      rw [heq2]
      refine (hasDerivAt_exp_smul_const (-D_mat) τ).congr_deriv ?_
      have hτ_eq : τ • (-D_mat) = ((-τ : ℝ) : ℂ) • D_mat := by ext i j; simp
      rw [hτ_eq]
    refine (hd1.fun_mul hd2).congr_deriv ?_
    rw [← hdrift_eq τ]
    dsimp only [Φ]
    simp only [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
  let E_fn : ℝ → ℝ := fun τ => ((Φ τ)ᴴ * Φ τ).trace.re
  let E_deriv : ℝ → ℝ := fun τ =>
    (((K₁ τ * Φ τ + Φ τ * K₂ τ)ᴴ * Φ τ + (Φ τ)ᴴ * (K₁ τ * Φ τ + Φ τ * K₂ τ)).trace.re)
  let conjCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := conjTranspose
        map_add' := conjTranspose_add
        map_smul' := fun r M => by ext i j; simp [Complex.real_smul] }
  let trReCLM : Matrix n n ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M.trace.re
        map_add' := fun M₁ M₂ => by simp [trace_add]
        map_smul' := fun r M => by simp [trace_smul] }
  have hE_deriv : ∀ τ : ℝ, HasDerivAt E_fn (E_deriv τ) τ := by
    intro τ
    have hc : HasDerivAt (fun s : ℝ => (Φ s)ᴴ) ((K₁ τ * Φ τ + Φ τ * K₂ τ)ᴴ) τ :=
      show HasDerivAt (conjCLM ∘ Φ) (conjCLM (K₁ τ * Φ τ + Φ τ * K₂ τ)) τ from
        conjCLM.hasFDerivAt.comp_hasDerivAt τ (hΦ_deriv τ)
    exact show HasDerivAt (trReCLM ∘ fun s => (Φ s)ᴴ * Φ s) (E_deriv τ) τ from
      trReCLM.hasFDerivAt.comp_hasDerivAt τ (hc.fun_mul (hΦ_deriv τ))
  have hE_pos : ∀ τ : ℝ, 0 < E_fn τ := by
    intro τ
    have hΨ_unit : IsUnit Ψ_t := by
      dsimp only [Ψ_t, tiltedPsi]
      have hsc_ne : (((Real.sqrt (tiltedZ ρ₀ A t))⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hZ).ne')
      let c := (((Real.sqrt (tiltedZ ρ₀ A t))⁻¹ : ℝ) : ℂ)
      have hc_unit : IsUnit (c • (1 : Matrix n n ℂ)) :=
        (⟨c • 1, c⁻¹ • 1,
          by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
            mul_inv_cancel₀ hsc_ne, one_smul],
          by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
            inv_mul_cancel₀ hsc_ne, one_smul]⟩ : (Matrix n n ℂ)ˣ).isUnit
      have hsm_eq : c • (J_t * Ω) = (c • (1 : Matrix n n ℂ)) * (J_t * Ω) := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [hsm_eq]
      exact hc_unit.mul (hJt_unit.mul hΩ)
    have hΦ_unit : IsUnit (Φ τ) :=
      ((Matrix.isUnit_exp _).mul hΨ_unit).mul (Matrix.isUnit_exp _)
    exact trace_conjTranspose_mul_self_pos_of_isUnit hΦ_unit
  have hE0 : E_fn 0 = 1 := by
    have hΦ0 : Φ 0 = Ψ_t := by dsimp only [Φ]; simp
    dsimp only [E_fn]
    rw [hΦ0, ← hsNorm_sq, hsNorm_tiltedPsi_eq_one ρ₀ A F Ω hA rfl t hZ, one_pow]
  have hE_deriv_bd : ∀ τ : ℝ, |τ| ≤ 1 →
      |E_deriv τ| ≤ 2 * (α₁ + α₂ + 2 * β₂ * |τ|) * E_fn τ := by
    intro τ hτ
    have hrew : E_deriv τ =
        2 * ((Φ τ)ᴴ * hermPart (K₁ τ) * Φ τ).trace.re +
          2 * (((Φ τ)ᴴ * Φ τ) * hermPart (K₂ τ)).trace.re := by
      dsimp only [E_deriv, hermPart]
      have htr1 : ((K₁ τ * Φ τ)ᴴ * Φ τ + (Φ τ)ᴴ * (K₁ τ * Φ τ)).trace =
          (2 : ℂ) * ((Φ τ)ᴴ * ((1 / 2 : ℂ) • (K₁ τ + (K₁ τ)ᴴ)) * Φ τ).trace := by
        simp only [conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
          Matrix.add_mul, trace_smul, trace_add, smul_eq_mul, Matrix.mul_assoc]
        ring
      have htr2 : ((Φ τ * K₂ τ)ᴴ * Φ τ + (Φ τ)ᴴ * (Φ τ * K₂ τ)).trace =
          (2 : ℂ) * (((Φ τ)ᴴ * Φ τ) * ((1 / 2 : ℂ) • (K₂ τ + (K₂ τ)ᴴ))).trace := by
        simp only [conjTranspose_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          Matrix.mul_add, trace_add]
        have hcyc : ((K₂ τ)ᴴ * (Φ τ)ᴴ * Φ τ).trace = (((Φ τ)ᴴ * Φ τ) * (K₂ τ)ᴴ).trace := by
          rw [Matrix.mul_assoc (K₂ τ)ᴴ, trace_mul_comm]
        have hassoc : (Φ τ)ᴴ * (Φ τ * K₂ τ) = ((Φ τ)ᴴ * Φ τ) * K₂ τ :=
          (Matrix.mul_assoc _ _ _).symm
        rw [hcyc, hassoc]
        ring
      have hsplit : ((K₁ τ * Φ τ + Φ τ * K₂ τ)ᴴ * Φ τ +
          (Φ τ)ᴴ * (K₁ τ * Φ τ + Φ τ * K₂ τ)).trace =
          ((K₁ τ * Φ τ)ᴴ * Φ τ + (Φ τ)ᴴ * (K₁ τ * Φ τ)).trace +
            ((Φ τ * K₂ τ)ᴴ * Φ τ + (Φ τ)ᴴ * (Φ τ * K₂ τ)).trace := by
        simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add]
        abel
      have h2eq : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [hsplit, htr1, htr2, h2eq, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [hrew]
    have hb1 : |((Φ τ)ᴴ * hermPart (K₁ τ) * Φ τ).trace.re| ≤
        opNorm (hermPart (K₁ τ)) * E_fn τ :=
      abs_trace_conj_herm_le (Φ τ) (isHermitian_hermPart (K₁ τ))
    have hb2 : |(((Φ τ)ᴴ * Φ τ) * hermPart (K₂ τ)).trace.re| ≤
        opNorm (hermPart (K₂ τ)) * E_fn τ :=
      abs_trace_psd_mul_herm_le (posSemidef_conjTranspose_mul_self (Φ τ))
        (isHermitian_hermPart (K₂ τ))
    have hE_nn : 0 ≤ E_fn τ := (hE_pos τ).le
    have hl1 := mul_le_mul_of_nonneg_right (hleft τ hτ) hE_nn
    have hr1 := mul_le_mul_of_nonneg_right (hright τ hτ) hE_nn
    calc |2 * ((Φ τ)ᴴ * hermPart (K₁ τ) * Φ τ).trace.re +
            2 * (((Φ τ)ᴴ * Φ τ) * hermPart (K₂ τ)).trace.re|
        ≤ |2 * ((Φ τ)ᴴ * hermPart (K₁ τ) * Φ τ).trace.re| +
            |2 * (((Φ τ)ᴴ * Φ τ) * hermPart (K₂ τ)).trace.re| := abs_add_le _ _
      _ = 2 * |((Φ τ)ᴴ * hermPart (K₁ τ) * Φ τ).trace.re| +
            2 * |(((Φ τ)ᴴ * Φ τ) * hermPart (K₂ τ)).trace.re| := by
          simp [abs_mul]
      _ ≤ 2 * (opNorm (hermPart (K₁ τ)) * E_fn τ) +
            2 * (opNorm (hermPart (K₂ τ)) * E_fn τ) := by linarith
      _ ≤ 2 * (α₁ * E_fn τ) + 2 * ((α₂ + 2 * β₂ * |τ|) * E_fn τ) := by linarith
      _ = 2 * (α₁ + α₂ + 2 * β₂ * |τ|) * E_fn τ := by ring
  let L_fn : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * Real.log (E_fn τ)
  have hL_deriv : ∀ τ : ℝ, HasDerivAt L_fn ((1 / 2 : ℝ) * (E_deriv τ / E_fn τ)) τ :=
    fun τ => ((hE_deriv τ).log (hE_pos τ).ne').const_mul (1 / 2 : ℝ)
  have hL0 : L_fn 0 = 0 := by dsimp only [L_fn]; rw [hE0, Real.log_one, mul_zero]
  have hL_rate : ∀ τ : ℝ, |τ| ≤ 1 →
      |(1 / 2 : ℝ) * (E_deriv τ / E_fn τ)| ≤ α₁ + α₂ + 2 * β₂ * |τ| := by
    intro τ hτ
    have hEp := hE_pos τ
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_of_pos hEp]
    have hdiv := (div_le_iff₀ hEp).mpr (hE_deriv_bd τ hτ)
    linarith
  let B_fn : ℝ → ℝ := fun u => (α₁ + α₂) * u + β₂ * u ^ 2
  have hB_deriv : ∀ u : ℝ, HasDerivAt B_fn ((α₁ + α₂) + 2 * β₂ * u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => (α₁ + α₂) * x) (α₁ + α₂) u := by
      simpa using (hasDerivAt_id u).const_mul (α₁ + α₂)
    have h2 : HasDerivAt (fun x : ℝ => β₂ * x ^ 2) (2 * β₂ * u) u := by
      refine ((hasDerivAt_pow 2 u).const_mul β₂).congr_deriv ?_
      ring
    exact h1.add h2
  have hB0 : B_fn 0 = 0 := by dsimp only [B_fn]; ring
  intro s hs
  have hL_le : L_fn s ≤ B_fn |s| := by
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0]
      refine image_le_of_deriv_right_le_deriv_boundary
        (a := 0) (b := s)
        (fun u _ => (hL_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hL_deriv u).hasDerivWithinAt)
        (by rw [hL0, hB0])
        (fun u _ => (hB_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hB_deriv u).hasDerivWithinAt)
        (fun u hu => ?_)
        ⟨hs0, le_rfl⟩
      have hu_abs : |u| = u := abs_of_nonneg hu.1
      have hu1 : |u| ≤ 1 := by rw [hu_abs]; linarith [hu.2, abs_of_nonneg hs0 ▸ hs]
      have hbd := (le_abs_self _).trans (hL_rate u hu1)
      rwa [hu_abs] at hbd
    · have hns0 : 0 ≤ -s := neg_nonneg.mpr hs0
      rw [abs_of_nonpos hs0]
      let f_neg : ℝ → ℝ := fun u => L_fn (-u)
      have hf_deriv : ∀ u : ℝ, HasDerivAt f_neg (-((1 / 2 : ℝ) * (E_deriv (-u) / E_fn (-u)))) u := by
        intro u
        have hcomp := (hL_deriv (-u)).comp u (hasDerivAt_neg u)
        exact hcomp.congr_deriv (by ring)
      have hfle := image_le_of_deriv_right_le_deriv_boundary
        (a := 0) (b := -s)
        (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hf_deriv u).hasDerivWithinAt)
        (by dsimp only [f_neg]; rw [neg_zero, hL0, hB0])
        (fun u _ => (hB_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hB_deriv u).hasDerivWithinAt)
        (fun u hu => ?_)
        ⟨hns0, le_rfl⟩
      · simpa [f_neg] using hfle
      · have hu_abs : |-u| = u := by rw [abs_neg, abs_of_nonneg hu.1]
        have hu1 : |-u| ≤ 1 := by rw [hu_abs]; linarith [hu.2, abs_of_nonpos hs0 ▸ hs]
        have hbd := (neg_le_abs _).trans (hL_rate (-u) hu1)
        rwa [hu_abs] at hbd
  have hhs_eq : hsNorm (Φ s) = Real.exp (L_fn s) := by
    unfold hsNorm
    change Real.sqrt (E_fn s) = Real.exp ((1 / 2 : ℝ) * Real.log (E_fn s))
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hE_pos s)]
    congr 1; ring
  rw [hhs_eq]
  refine Real.exp_le_exp.mpr (hL_le.trans (le_of_eq ?_))
  dsimp only [B_fn]
  rw [sq_abs]

/-! ### Geometric helpers for `D_loc` under `ArmGeometry.IsAdmissibleGeom` -/

lemma distToSet_le_of_mem {D : ℕ} (x : Site D) {S : Finset (Site D)} {w : Site D}
    (hw : w ∈ S) : distToSet x S ≤ siteDist x w := by
  have hne : S.Nonempty := ⟨w, hw⟩
  unfold distToSet
  split_ifs
  exact (S.image (siteDist x)).min'_le (siteDist x w) (Finset.mem_image_of_mem _ hw)

lemma exists_mem_eq_distToSet {D : ℕ} (x : Site D) {S : Finset (Site D)}
    (hS : S.Nonempty) : ∃ w ∈ S, siteDist x w = distToSet x S := by
  unfold distToSet
  split_ifs
  have hmem := (S.image (siteDist x)).min'_mem (hS.image _)
  exact Finset.mem_image.mp hmem

lemma admissibleGeom_card_le {D p : ℕ} {Λ : Finset (Site D)}
    (hp : 1 ≤ p) {c_star C_geom : ℝ} (hcstar : 0 < c_star) (hCgeom : 0 < C_geom)
    (geom : ArmGeometry Λ p) (hgeom : geom.IsAdmissibleGeom c_star C_geom) :
    (Λ.card : ℝ) ≤ 9 * Real.exp ((c_star + 2 * C_geom) * geom.g) := by
  have hg0 : 0 < geom.g := lt_of_lt_of_le zero_lt_one geom.hg
  rcases hgeom with hord | ⟨H_side, hwid⟩
  · rcases geom.K_nonempty ⟨0, hp⟩ with ⟨x₀, hx₀⟩
    have hxΛ : x₀ ∈ Λ := geom.U_sub ⟨0, hp⟩ (geom.K_sub ⟨0, hp⟩ hx₀)
    have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, hxΛ⟩)
    have hlog := hord.2.2.2
    have hle : Real.log (Λ.card : ℝ) ≤ (c_star + 2 * C_geom) * geom.g :=
      hlog.trans (by nlinarith)
    calc (Λ.card : ℝ) = Real.exp (Real.log (Λ.card : ℝ)) := (Real.exp_log hcard_pos).symm
      _ ≤ Real.exp ((c_star + 2 * C_geom) * geom.g) := Real.exp_le_exp.mpr hle
      _ ≤ 9 * Real.exp ((c_star + 2 * C_geom) * geom.g) := by
          linarith [Real.exp_pos ((c_star + 2 * C_geom) * geom.g)]
  · rcases hwid with ⟨hD2, hH1, hbox, _, _, _, _, _, hlogH⟩
    let kH : ℕ := Nat.floor H_side
    have hsub_ball : Λ.filter (fun y => siteDist y 0 ≤ D * kH) = Λ := by
      rw [Finset.filter_eq_self]
      intro y hy
      unfold siteDist
      calc ∑ k : Fin D, (y k - (0 : Site D) k).natAbs
          ≤ ∑ _k : Fin D, kH := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h0 : (0 : Site D) k = 0 := rfl
            rw [h0, sub_zero]
            refine Nat.le_floor ?_
            have habs := hbox y hy k
            have hnat : (((y k).natAbs : ℕ) : ℝ) = |(y k : ℝ)| := by
              rw [Nat.cast_natAbs, Int.cast_abs]
            rwa [hnat]
        _ = D * kH := by simp
    have hcard_nat : Λ.card ≤ (2 * (D * kH) + 1) ^ D := by
      have hb := card_ball_le Λ 0 (D * kH)
      rwa [hsub_ball] at hb
    have hcard_D2 : (2 * (D * kH) + 1) ^ D = (2 * (2 * kH) + 1) ^ 2 := by rw [hD2]
    have hcard_real : (Λ.card : ℝ) ≤ ((2 * (2 * kH) + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hcard_nat.trans_eq hcard_D2
    have hkH_le : (kH : ℝ) ≤ H_side := Nat.floor_le (by linarith)
    have hbase : ((2 * (2 * kH) + 1 : ℕ) : ℝ) ≤ 3 * (2 * H_side) := by
      push_cast; linarith
    have h2H_pos : 0 < 2 * H_side := by linarith
    have h2H_le : 2 * H_side ≤ Real.exp (C_geom * geom.g) := by
      rw [← Real.exp_log h2H_pos]
      exact Real.exp_le_exp.mpr hlogH
    calc (Λ.card : ℝ)
        ≤ ((2 * (2 * kH) + 1 : ℕ) : ℝ) ^ 2 := hcard_real
      _ ≤ (3 * (2 * H_side)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 2
      _ = 9 * (2 * H_side) ^ 2 := by ring
      _ ≤ 9 * (Real.exp (C_geom * geom.g)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2H_le 2) (by norm_num)
      _ = 9 * Real.exp (2 * C_geom * geom.g) := by
          rw [sq, ← Real.exp_add]; congr 2; ring
      _ ≤ 9 * Real.exp ((c_star + 2 * C_geom) * geom.g) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)

lemma admissibleGeom_ball_not_sub_Uplus_rad_ge {D p : ℕ} {Λ : Finset (Site D)}
    {c_star C_geom : ℝ} (geom : ArmGeometry Λ p)
    (hgeom : geom.IsAdmissibleGeom c_star C_geom)
    (i : Fin p) {z : Site D} (hz : z ∈ geom.K i) (r : ℕ)
    (hnot : ¬ ((Λ.filter fun y => siteDist y z ≤ r) ⊆ geom.Uplus i)) :
    geom.g / 8 ≤ (r : ℝ) := by
  rcases Finset.not_subset.mp hnot with ⟨y, hy_ball, hy_notU⟩
  rcases Finset.mem_filter.mp hy_ball with ⟨hyΛ, hyz_le⟩
  have hdist_Ki : (distToSet y (geom.K i) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (distToSet_le_of_mem y hz).trans hyz_le
  rcases hgeom with hord | ⟨H_side, hwid⟩
  · have hgt : geom.g / 8 < (distToSet y (geom.K i) : ℝ) := by
      by_contra hle
      push Not at hle
      exact hy_notU (hord.2.1 i y hyΛ hle)
    linarith
  · rcases hwid with ⟨_, _, _, hKsep, _, hV_sub, _, _, _⟩
    have hnot_all : ¬ ∀ k : Fin p, k ≠ i →
        3 * (distToSet y (geom.K i) : ℝ) ≤ (distToSet y (geom.K k) : ℝ) :=
      fun hall => hy_notU (hV_sub i y hyΛ hall)
    push Not at hnot_all
    rcases hnot_all with ⟨k, hki, hlt3⟩
    rcases exists_mem_eq_distToSet y (geom.K_nonempty k) with ⟨w, hw, hyw_eq⟩
    have hzw_ge : geom.g ≤ (siteDist z w : ℝ) := hKsep i k hki.symm z hz w hw
    have htri : (siteDist z w : ℝ) ≤ (siteDist y z : ℝ) + (siteDist y w : ℝ) := by
      have h1 := siteDist_triangle z y w
      rw [siteDist_symm z y] at h1
      exact_mod_cast h1
    have hyw_lt : (siteDist y w : ℝ) < 3 * (r : ℝ) := by
      rw [hyw_eq]; linarith
    have hyz_leR : (siteDist y z : ℝ) ≤ (r : ℝ) := by exact_mod_cast hyz_le
    have hg0 : 0 ≤ geom.g := le_trans zero_le_one geom.hg
    linarith

/-- Helper: `hermPart (X + Y) = hermPart X + hermPart Y`. -/
lemma hermPart_add {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    hermPart (X + Y) = hermPart X + hermPart Y := by
  unfold hermPart
  rw [conjTranspose_add]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Helper: `hermPart (X - Y) = hermPart X - hermPart Y`. -/
lemma hermPart_sub {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    hermPart (X - Y) = hermPart X - hermPart Y := by
  unfold hermPart
  rw [conjTranspose_sub]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Helper: `hermPart (X - hermPart X) = 0`. -/
lemma hermPart_sub_hermPart {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    hermPart (X - hermPart X) = 0 := by
  rw [hermPart_sub]
  have h2 : hermPart (hermPart X) = hermPart X := by
    change (1 / 2 : ℂ) • (hermPart X + (hermPart X)ᴴ) = hermPart X
    rw [(isHermitian_hermPart X).eq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [h2, sub_self]

/-- Helper: `hermPart (((a : ℝ) : ℂ) • 1) = ((a : ℝ) : ℂ) • 1`. -/
lemma hermPart_real_smul_one {n : Type*} [Fintype n] [DecidableEq n] (a : ℝ) :
    hermPart (((a : ℝ) : ℂ) • (1 : Matrix n n ℂ)) = ((a : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  unfold hermPart
  rw [conjTranspose_smul, conjTranspose_one]
  have hst : star ((a : ℝ) : ℂ) = ((a : ℝ) : ℂ) := Complex.conj_ofReal a
  rw [hst]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private lemma sum_fin_sub_telescope {G : Type*} [AddCommGroup G] :
    ∀ (m : ℕ) (f : ∀ k, k ≤ m → G),
      ∑ r : Fin m, (f (r.val + 1) r.isLt - f r.val r.isLt.le) =
        f m le_rfl - f 0 (Nat.zero_le m)
  | 0, _ => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub_telescope m (fun k hk => f k (hk.trans (Nat.le_succ m)))
    dsimp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [ih]
    abel

private abbrev ChoiceIdx {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) : Unit ⊕ Fin p → Type
  | Sum.inl () => ArmFieldIdx A
  | Sum.inr i => Fin (A.arm i).numStrings

private instance {D d p R_A L_max : ℕ} {J_A : ℝ} {Λ : Finset (Site D)}
    {geom : ArmGeometry Λ p} {B : SiteBasis d}
    (A : ArmCanonicalField geom B R_A L_max J_A) (choice : Unit ⊕ Fin p) :
    Fintype (ChoiceIdx A choice) := by
  cases choice with
  | inl u => cases u; exact inferInstance
  | inr i => exact inferInstance

private lemma lem_8_2_exp_conj_diff_le {n : Type*} [Fintype n] [DecidableEq n]
    (Z X : Matrix n n ℂ) (z_sc : ℂ) {K : ℝ} (τ : ℝ)
    (hbd : ∀ s : ℝ, |s| ≤ |τ| →
      opNorm ((Z - z_sc • (1 : Matrix n n ℂ)) *
          (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) -
        (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) *
          (Z - z_sc • (1 : Matrix n n ℂ))) ≤ K) :
    opNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-τ : ℝ) : ℂ) • Z) - X) ≤
      K * |τ| := by
  have hmvt := opNorm_sub_zero_le_of_hasDerivAt τ (hasDerivAt_exp_conj Z X) fun s hs => by
    have hcomm_sc :
        Z * (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) -
          (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) * Z =
        (Z - z_sc • 1) *
          (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) -
          (NormedSpace.exp (((s : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-s : ℝ) : ℂ) • Z)) *
            (Z - z_sc • 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hcomm_sc]
    exact hbd s hs
  have h0 : NormedSpace.exp (((0 : ℝ) : ℂ) • Z) * X * NormedSpace.exp (((-0 : ℝ) : ℂ) • Z) = X := by
    simp
  rwa [h0] at hmvt

private lemma lem_8_2_telescope_step
    {D d p R_H maxDeg R_A m_max L_max : ℕ} {J_H J_A : ℝ}
    {Λ : Finset (Site D)} {H : LocalHamiltonian (d := d) Λ}
    (hH : H.total.IsHermitian) (geom : ArmGeometry Λ p) {B : SiteBasis d}
    {J_s : Type} [Fintype J_s] (c_s : J_s → Site D) (w_s : J_s → ℝ)
    (hw_s_nn : ∀ j, 0 ≤ w_s j)
    (hc_s_mult : ∀ x : Site D, (Finset.univ.filter fun j : J_s => c_s j = x).card ≤ max 1 (p * L_max))
    {v σ : ℝ} (hw_s_sumV : ∑ j : J_s, (w_s j) ^ 2 ≤ v)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hrange : H.range ≤ R_H) (hstr : H.strength ≤ J_H) (hdeg : H.maxDegree ≤ maxDeg)
    (hL_le : L_max ≤ p * L_max) (hJA_le : J_A ≤ max J_A 1)
    {prof1 prof2 prof3 prof_erf_comm prof4 : ℝ → ℝ}
    (hprof0_pos : ∀ lam, 0 < lam → 0 < fieldProfile D d R_A lam)
    (hprof1_pos : ∀ lam, 0 < lam → 0 < prof1 lam)
    (hprof4_pos : ∀ lam, 0 < lam → 0 < prof4 lam)
    (hconj1_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ)
      (X M : Matrix (Config Λ d) (Config Λ d) ℂ),
      IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) (fieldProfile D d R_A) (max J_A 1) M →
        HasAllShellWeights centers weights (fieldProfile D d R_A) X →
          HasAllShellWeights centers weights prof1 (M * X * M⁻¹))
    (herf1_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
      (∀ j, 0 ≤ weights j) → ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
        HasAllShellWeights centers weights prof1 X →
          HasAllShellWeights centers weights prof2 (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ X))
    (hconj3_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ)
      (X M : Matrix (Config Λ d) (Config Λ d) ℂ),
      IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) (fieldProfile D d R_A) (max J_A 1) M →
        HasAllShellWeights centers weights prof2 X →
          HasAllShellWeights centers weights prof3 (M * X * M⁻¹))
    (herf_comm_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ),
      (∀ j, 0 ≤ weights j) → ∀ (X : Matrix (Config Λ d) (Config Λ d) ℂ),
        HasAllShellWeights centers weights
          (fun lam => 2 * fieldProfile D d R_A (lam + 2) * prof1 (2 * lam + 3) /
            (1 - Real.exp (-1)) ^ 2) X →
          HasAllShellWeights centers weights prof_erf_comm (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ X))
    (hconj4_gen : ∀ {J : Type} [Fintype J] (centers : J → Site D) (weights : J → ℝ)
      (X M : Matrix (Config Λ d) (Config Λ d) ℂ),
      IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) (fieldProfile D d R_A) (max J_A 1) M →
        HasAllShellWeights centers weights prof_erf_comm X →
          HasAllShellWeights centers weights prof4 (M * X * M⁻¹))
    {C_max13 C_81_left : ℝ}
    (hC81_pos : 0 < C_81_left)
    (hprof1_le : prof1 1 ≤ C_max13) (hprof3_le : prof3 1 ≤ C_max13)
    (heq81_gen : ∀ {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
      (c₁ : J₁ → Site D) (b : J₁ → ℝ) (c₂ : J₂ → Site D) (c : J₂ → ℝ)
      (X Y : Matrix (Config Λ d) (Config Λ d) ℂ),
      (∀ j, 0 ≤ b j) → (∀ k, 0 ≤ c k) →
      (∀ x, (Finset.univ.filter fun j => c₁ j = x).card ≤ max 1 (p * L_max)) →
      (∀ x, (Finset.univ.filter fun k => c₂ k = x).card ≤ max 1 (p * L_max)) →
      HasShellWeights c₁ b C_max13 1 X → HasShellWeights c₂ c C_max13 1 Y →
      opNorm (X * Y - Y * X) ≤
        C_81_left * Real.sqrt (∑ j, (b j) ^ 2) * Real.sqrt (∑ k, (c k) ^ 2))
    (A_ns : Matrix (Config Λ d) (Config Λ d) ℂ)
    (hA_star_sh : HasAllShellWeights c_s w_s (fieldProfile D d R_A) A_ns)
    {k_r : ℕ} (hkr_max : k_r < m_max)
    (Pr : Matrix (Config Λ d) (Config Λ d) ℂ)
    (hPr_adm : IsAdmissibleLineEvol geom k_r (p * L_max) (fieldProfile D d R_A) (max J_A 1) Pr)
    (G_gen : ComplexCanonicalField (Λ := Λ) B)
    (hG_gen : IsBoundedArmGen geom R_A L_max J_A G_gen) :
    let P_next := Pr * NormedSpace.exp G_gen.toMatrix
    let C_schur := (((max 1 (p * L_max) : ℕ) : ℝ) + 1) *
      ((1 + Real.exp (-(1 / 2 : ℝ))) / (1 - Real.exp (-(1 / 2 : ℝ)))) ^ D
    opNorm ((P_next * erfAdH hH σ (P_next⁻¹ * A_ns * P_next) * P_next⁻¹) -
        (Pr * erfAdH hH σ (Pr⁻¹ * A_ns * Pr) * Pr⁻¹)) ≤
      (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur) * σ *
        Real.sqrt G_gen.normW * Real.sqrt v := by
  have _ : True ∧ True ∧ True ∧ True ∧ True :=
    ⟨by have := hrange; trivial, by have := hstr; trivial, by have := hdeg; trivial,
     by have := hσ1; trivial, by have := hC81_pos; trivial⟩
  intro P_next C_schur
  let prof0 := fieldProfile D d R_A
  let L_cap := p * L_max
  let M_mult := max 1 L_cap
  let J_cap := max J_A 1
  let Br := G_gen.toMatrix
  let Br_ns := Br - G_gen.scalar • (1 : Matrix (Config Λ d) (Config Λ d) ℂ)
  have hPr_unit : IsUnit Pr :=
    (hPr_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le)).1
  have hPr_det : IsUnit Pr.det := (Matrix.isUnit_iff_isUnit_det Pr).mp hPr_unit
  have hPr_mul_inv : Pr * Pr⁻¹ = 1 := Matrix.mul_nonsing_inv Pr hPr_det
  let Q_fn : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    Pr * NormedSpace.exp (((τ : ℝ) : ℂ) • Br)
  let Qinv_fn : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    NormedSpace.exp (((-τ : ℝ) : ℂ) • Br) * Pr⁻¹
  have hQ_mul_inv : ∀ τ : ℝ, Q_fn τ * Qinv_fn τ = 1 := by
    intro τ
    dsimp only [Q_fn, Qinv_fn]
    have hc : Commute (((τ : ℝ) : ℂ) • Br) (((-τ : ℝ) : ℂ) • Br) :=
      (Commute.refl Br).smul_left _ |>.smul_right _
    calc (Pr * NormedSpace.exp (((τ : ℝ) : ℂ) • Br)) *
          (NormedSpace.exp (((-τ : ℝ) : ℂ) • Br) * Pr⁻¹)
        = Pr * (NormedSpace.exp (((τ : ℝ) : ℂ) • Br) *
            NormedSpace.exp (((-τ : ℝ) : ℂ) • Br)) * Pr⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Pr * 1 * Pr⁻¹ := by
          rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
          have : ((τ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) = 0 := by push_cast; ring
          rw [this, zero_smul, NormedSpace.exp_zero]
      _ = 1 := by rw [Matrix.mul_one, hPr_mul_inv]
  have hQ_inv_eq : ∀ τ : ℝ, (Q_fn τ)⁻¹ = Qinv_fn τ :=
    fun τ => Matrix.inv_eq_right_inv (hQ_mul_inv τ)
  have hQinv_mul : ∀ τ : ℝ, Qinv_fn τ * Q_fn τ = 1 := by
    intro τ
    have hunit : IsUnit (Q_fn τ) := hPr_unit.mul (Matrix.isUnit_exp _)
    rw [← hQ_inv_eq τ]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  let Y_fn : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    Qinv_fn τ * A_ns * Q_fn τ
  let φ_fn : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ
  have hφ0 : φ_fn 0 = Pr * erfAdH hH σ (Pr⁻¹ * A_ns * Pr) * Pr⁻¹ := by
    have hQ0 : Q_fn 0 = Pr := by dsimp only [Q_fn]; simp
    have hQi0 : Qinv_fn 0 = Pr⁻¹ := by rw [← hQ_inv_eq 0, hQ0]
    dsimp only [φ_fn, Y_fn]; rw [hQ0, hQi0]
  have hφ1 : φ_fn 1 = P_next * erfAdH hH σ (P_next⁻¹ * A_ns * P_next) * P_next⁻¹ := by
    have hQ1 : Q_fn 1 = P_next := by dsimp only [Q_fn, P_next, Br]; simp
    have hQi1 : Qinv_fn 1 = P_next⁻¹ := by rw [← hQ_inv_eq 1, hQ1]
    dsimp only [φ_fn, Y_fn]; rw [hQ1, hQi1]
  let E_clm : Matrix (Config Λ d) (Config Λ d) ℂ →L[ℝ]
      Matrix (Config Λ d) (Config Λ d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := erfAdH hH σ
        map_add' := fun M₁ M₂ => by unfold erfAdH; exact spectralMult_add _ _ M₁ M₂
        map_smul' := fun c M => by
          unfold erfAdH; simp only [RingHom.id_apply]
          exact spectralMult_smul _ _ ((c : ℝ) : ℂ) M }
  let φ_deriv : ℝ → Matrix (Config Λ d) (Config Λ d) ℂ := fun τ =>
    ((Q_fn τ * Br_ns * Qinv_fn τ) * (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) -
      (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) * (Q_fn τ * Br_ns * Qinv_fn τ)) -
    Q_fn τ * erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns) * Qinv_fn τ
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ_fn (φ_deriv τ) τ := by
    intro τ
    have heqQ : Q_fn = fun s : ℝ => Pr * NormedSpace.exp (s • Br) := by
      funext s; dsimp only [Q_fn]; simp
    have heqQi : Qinv_fn = fun s : ℝ => NormedSpace.exp (s • (-Br)) * Pr⁻¹ := by
      funext s; dsimp only [Qinv_fn]; congr 2; ext i j; simp
    have hdQ : HasDerivAt Q_fn (Q_fn τ * Br) τ := by
      have h0 : HasDerivAt (fun s : ℝ => Pr * NormedSpace.exp (s • Br))
          (Pr * (NormedSpace.exp (τ • Br) * Br)) τ :=
        (hasDerivAt_exp_smul_const Br τ).const_mul Pr
      rw [← heqQ] at h0
      refine h0.congr_deriv ?_
      dsimp only [Q_fn]; simp [Matrix.mul_assoc]
    have hdQi : HasDerivAt Qinv_fn ((-Br) * Qinv_fn τ) τ := by
      have h0 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-Br)) * Pr⁻¹)
          (((-Br) * NormedSpace.exp (τ • (-Br))) * Pr⁻¹) τ :=
        (hasDerivAt_exp_smul_const' (-Br) τ).mul_const Pr⁻¹
      rw [← heqQi] at h0
      refine h0.congr_deriv ?_
      have hτ_eq : τ • (-Br) = ((-τ : ℝ) : ℂ) • Br := by ext i j; simp
      rw [hτ_eq]; dsimp only [Qinv_fn]; simp [Matrix.mul_assoc]
    have hdY : HasDerivAt Y_fn (-(Br_ns * Y_fn τ - Y_fn τ * Br_ns)) τ := by
      have hd1 := (hdQi.mul_const A_ns).fun_mul hdQ
      refine hd1.congr_deriv ?_
      dsimp only [Y_fn, Br_ns]
      simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have hdE : HasDerivAt (fun s : ℝ => erfAdH hH σ (Y_fn s))
        (-erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns)) τ := by
      have h0 := E_clm.hasFDerivAt.comp_hasDerivAt τ hdY
      refine h0.congr_deriv ?_
      change erfAdH hH σ (-(Br_ns * Y_fn τ - Y_fn τ * Br_ns)) = _
      unfold erfAdH
      rw [← neg_one_smul ℂ (Br_ns * Y_fn τ - Y_fn τ * Br_ns), spectralMult_smul,
        neg_one_smul]
    refine ((hdQ.fun_mul hdE).fun_mul hdQi).congr_deriv ?_
    dsimp only [φ_deriv, Br_ns]
    have hQiQ : ∀ X : Matrix (Config Λ d) (Config Λ d) ℂ,
        Qinv_fn τ * (Q_fn τ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hQinv_mul τ, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hQiQ, hQ_mul_inv τ]
    abel
  have hφ_deriv_bd : ∀ τ : ℝ, |τ| ≤ |1| →
      opNorm (φ_deriv τ) ≤
        (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur) * σ *
          Real.sqrt G_gen.normW * Real.sqrt v := by
    intro τ hτ
    rw [abs_one] at hτ
    rcases hG_gen with ⟨hr_supp, hr_range, hr_coeff, hr_lev⟩
    have hr_K : ∀ j, ∃ i : Fin p, G_gen.center j ∈ geom.K i := by
      intro j; rcases hr_supp j with ⟨i, hi⟩; exact ⟨i, hi (G_gen.center_mem j)⟩
    have hr_w_bd : ∀ j, 0 ≤ ‖G_gen.coeff j‖ ∧ ‖G_gen.coeff j‖ ≤ J_cap :=
      fun j => ⟨norm_nonneg _, (G_gen.coeff_bound j).trans (hr_coeff.trans hJA_le)⟩
    have hr_lev' : ∀ x rad,
        (Finset.univ.filter fun j => siteDist x (G_gen.center j) = rad).card ≤ L_cap :=
      fun x rad => (hr_lev x rad).trans hL_le
    have hr_mult : ∀ x : Site D,
        (Finset.univ.filter fun j => G_gen.center j = x).card ≤ M_mult :=
      fun x => (mult_le_of_level_bound hr_lev' x).trans (le_max_right 1 L_cap)
    have hBr_sh : HasAllShellWeights G_gen.center (fun j => ‖G_gen.coeff j‖) prof0 Br_ns :=
      complexCanonicalField_allShells G_gen hr_range
    have hexpBr_adm : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
        (NormedSpace.exp (((τ : ℝ) : ℂ) • Br)) :=
      IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
        G_gen.scalar G_gen.center (fun j => ‖G_gen.coeff j‖)
        hr_K hr_lev' hr_w_bd hBr_sh hτ
    have hQ_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap (Q_fn τ) :=
      (hPr_adm.mul hexpBr_adm).mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
    have hQinv_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap (Qinv_fn τ) := by
      rw [← hQ_inv_eq τ]
      exact (hQ_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le)).2
    have hQBr_sh : HasAllShellWeights G_gen.center (fun j => ‖G_gen.coeff j‖)
        prof1 (Q_fn τ * Br_ns * Qinv_fn τ) := by
      rw [← hQ_inv_eq τ]
      exact hconj1_gen G_gen.center (fun j => ‖G_gen.coeff j‖) Br_ns (Q_fn τ) hQ_adm hBr_sh
    have hY_sh : HasAllShellWeights c_s w_s prof1 (Y_fn τ) := by
      have hYeq : Y_fn τ = Qinv_fn τ * A_ns * (Qinv_fn τ)⁻¹ := by
        have hinv2 : (Qinv_fn τ)⁻¹ = Q_fn τ := Matrix.inv_eq_right_inv (hQinv_mul τ)
        rw [hinv2]
      rw [hYeq]
      exact hconj1_gen c_s w_s A_ns (Qinv_fn τ) hQinv_adm hA_star_sh
    have hQE_inv_sh : HasAllShellWeights c_s w_s prof3
        (Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ (Y_fn τ)) * Qinv_fn τ) := by
      have hE_sh := herf1_gen c_s w_s hw_s_nn (Y_fn τ) hY_sh
      rw [← hQ_inv_eq τ]
      exact hconj3_gen c_s w_s _ (Q_fn τ) hQ_adm hE_sh
    have hterm1_bd : opNorm
        ((Q_fn τ * Br_ns * Qinv_fn τ) * (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) -
          (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) * (Q_fn τ * Br_ns * Qinv_fn τ)) ≤
        C_81_left * σ * Real.sqrt G_gen.normW * Real.sqrt v := by
      let U1 := Q_fn τ * Br_ns * Qinv_fn τ
      let U2 := Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ (Y_fn τ)) * Qinv_fn τ
      have hscale : (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) = ((σ : ℝ) : ℂ) • U2 := by
        dsimp only [U2]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hσ0.ne', Complex.ofReal_one, one_smul]
      have hcomm_scale : U1 * (((σ : ℝ) : ℂ) • U2) - (((σ : ℝ) : ℂ) • U2) * U1 =
          ((σ : ℝ) : ℂ) • (U1 * U2 - U2 * U1) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      change opNorm (U1 * (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) -
        (Q_fn τ * erfAdH hH σ (Y_fn τ) * Qinv_fn τ) * U1) ≤ _
      rw [hscale, hcomm_scale]
      have hU1_sh : HasShellWeights G_gen.center (fun j => ‖G_gen.coeff j‖) C_max13 1 U1 :=
        (hQBr_sh 1 zero_lt_one).mono_const (fun _ => norm_nonneg _) hprof1_le
      have hU2_sh : HasShellWeights c_s w_s C_max13 1 U2 :=
        (hQE_inv_sh 1 zero_lt_one).mono_const hw_s_nn hprof3_le
      have h81 := heq81_gen G_gen.center (fun j => ‖G_gen.coeff j‖) c_s w_s
        U1 U2 (fun _ => norm_nonneg _) hw_s_nn hr_mult hc_s_mult hU1_sh hU2_sh
      unfold opNorm at h81 ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      have hsqV : Real.sqrt (∑ k : J_s, (w_s k) ^ 2) ≤ Real.sqrt v :=
        Real.sqrt_le_sqrt hw_s_sumV
      calc σ * ‖U1 * U2 - U2 * U1‖
          ≤ σ * (C_81_left * Real.sqrt G_gen.normW *
              Real.sqrt (∑ k : J_s, (w_s k) ^ 2)) :=
            mul_le_mul_of_nonneg_left h81 hσ0.le
        _ ≤ σ * (C_81_left * Real.sqrt G_gen.normW * Real.sqrt v) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqV (by positivity)) hσ0.le
        _ = C_81_left * σ * Real.sqrt G_gen.normW * Real.sqrt v := by ring
    have hterm2_bd : opNorm
        (Q_fn τ * erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns) * Qinv_fn τ) ≤
        (prof4 1 / (1 - Real.exp (-1))) * C_schur * σ *
          Real.sqrt G_gen.normW * Real.sqrt v := by
      let w_eff : Fin G_gen.numStrings → ℝ := fun j =>
        ‖G_gen.coeff j‖ *
          ∑ k : J_s, w_s k * Real.exp (-((siteDist (G_gen.center j) (c_s k) : ℝ) / 2))
      have hw_eff_nn : ∀ j, 0 ≤ w_eff j := fun j =>
        mul_nonneg (norm_nonneg _)
          (Finset.sum_nonneg fun k _ => mul_nonneg (hw_s_nn k) (Real.exp_nonneg _))
      have hcomm_sh := HasAllShellWeights.comm_left (fun _ => norm_nonneg _) hw_s_nn
        (fun μ hμ => (hprof0_pos μ hμ).le) (fun μ hμ => (hprof1_pos μ hμ).le)
        hBr_sh hY_sh
      have herf_c_sh := herf_comm_gen G_gen.center w_eff hw_eff_nn
        (Br_ns * Y_fn τ - Y_fn τ * Br_ns) hcomm_sh
      have hQ_c_sh : HasAllShellWeights G_gen.center w_eff prof4
          (Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) •
            erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns)) * Qinv_fn τ) := by
        rw [← hQ_inv_eq τ]
        exact hconj4_gen G_gen.center w_eff _ (Q_fn τ) hQ_adm herf_c_sh
      have hnorm_inv := (hQ_c_sh 1 zero_lt_one).opNorm_le_sum_weights hw_eff_nn
        (hprof4_pos 1 zero_lt_one).le zero_lt_one
      have hschur := schur_siteDist_bound (by norm_num : (0 : ℝ) < 1 / 2)
        G_gen.center (fun j => ‖G_gen.coeff j‖) c_s w_s
        (fun _ => norm_nonneg _) hw_s_nn hr_mult hc_s_mult
      have hsqrtM : Real.sqrt (((M_mult : ℝ) + 1) * ((M_mult : ℝ) + 1)) = (M_mult : ℝ) + 1 :=
        Real.sqrt_mul_self (by positivity)
      rw [hsqrtM] at hschur
      have h1ehalf : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have hw_eff_sum : ∑ j : Fin G_gen.numStrings, w_eff j ≤
          C_schur * Real.sqrt G_gen.normW * Real.sqrt v := by
        have hrew_sum : ∑ j : Fin G_gen.numStrings, w_eff j =
            ∑ j : Fin G_gen.numStrings, ∑ k : J_s,
              ‖G_gen.coeff j‖ * w_s k *
                Real.exp (-((1 / 2 : ℝ) * (siteDist (G_gen.center j) (c_s k) : ℝ))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [w_eff]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have : -((siteDist (G_gen.center j) (c_s k) : ℝ) / 2) =
              -((1 / 2 : ℝ) * (siteDist (G_gen.center j) (c_s k) : ℝ)) := by ring
          rw [this]; ring
        rw [hrew_sum]
        refine hschur.trans ?_
        have hsqV : Real.sqrt (∑ k : J_s, (w_s k) ^ 2) ≤ Real.sqrt v :=
          Real.sqrt_le_sqrt hw_s_sumV
        exact mul_le_mul_of_nonneg_left hsqV (by positivity)
      have hscale : Q_fn τ * erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns) * Qinv_fn τ =
          ((σ : ℝ) : ℂ) • (Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) •
            erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns)) * Qinv_fn τ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hσ0.ne', Complex.ofReal_one, one_smul]
      rw [hscale]
      unfold opNorm at hnorm_inv ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have hp4_nn : 0 ≤ prof4 1 / (1 - Real.exp (-1)) := by
        have := hprof4_pos 1 zero_lt_one; positivity
      calc σ * ‖Q_fn τ * (((σ⁻¹ : ℝ) : ℂ) •
              erfAdH hH σ (Br_ns * Y_fn τ - Y_fn τ * Br_ns)) * Qinv_fn τ‖
          ≤ σ * ((prof4 1 / (1 - Real.exp (-1))) *
              ∑ j : Fin G_gen.numStrings, w_eff j) :=
            mul_le_mul_of_nonneg_left hnorm_inv hσ0.le
        _ ≤ σ * ((prof4 1 / (1 - Real.exp (-1))) *
              (C_schur * Real.sqrt G_gen.normW * Real.sqrt v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_eff_sum hp4_nn) hσ0.le
        _ = (prof4 1 / (1 - Real.exp (-1))) * C_schur * σ *
              Real.sqrt G_gen.normW * Real.sqrt v := by ring
    unfold opNorm at hterm1_bd hterm2_bd ⊢
    refine (norm_sub_le _ _).trans ((add_le_add hterm1_bd hterm2_bd).trans (le_of_eq ?_))
    ring
  have hmvt := opNorm_sub_zero_le_of_hasDerivAt 1 hφ_deriv hφ_deriv_bd
  rw [abs_one, mul_one, hφ1, hφ0] at hmvt
  exact hmvt

private lemma lem_8_2_Dloc_tail
    {D d p m_max L_max : ℕ} {c_star C_geom J_A : ℝ}
    (hd0 : 0 < d) (hp : 1 ≤ p) (hcstar : 0 < c_star) (hCgeom : 0 < C_geom) (hJA : 0 ≤ J_A)
    {Λ : Finset (Site D)} (geom : ArmGeometry Λ p)
    (hgeom : geom.IsAdmissibleGeom c_star C_geom)
    (i : Fin p) {J_s : Type} [Fintype J_s]
    (a_star : ℝ) (c_s : J_s → Site D) (w_s : J_s → ℝ)
    (hc_s_K : ∀ j, ∃ k : Fin p, c_s j ∈ geom.K k)
    (hc_s_lev : ∀ (x : Site D) (rad : ℕ),
      (Finset.univ.filter fun j : J_s => siteDist x (c_s j) = rad).card ≤ p * L_max)
    (hw_s_bd : ∀ j, 0 ≤ w_s j ∧ w_s j ≤ max J_A 1)
    (hc_s_Ki : ∀ j, c_s j ∈ geom.K i)
    (hc_s_mult_L : ∀ x : Site D, (Finset.univ.filter fun j : J_s => c_s j = x).card ≤ L_max)
    (hw_s_JA : ∀ j, w_s j ≤ J_A + 1)
    {prof_B : ℝ → ℝ} (hprof_B_pos : ∀ lam, 0 < lam → 0 < prof_B lam)
    {C_ball_D : ℝ} (hCballD_pos : 0 < C_ball_D)
    (hball_gen : ∀ M : Matrix (Config Λ d) (Config Λ d) ℂ,
      IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) prof_B (max J_A 1) M →
        SatisfiesBallConj C_ball_D M)
    (D_star : Matrix (Config Λ d) (Config Λ d) ℂ)
    (hD_star_sh : HasAllShellWeights c_s w_s prof_B (D_star - ((a_star : ℝ) : ℂ) • 1))
    (τ : ℝ) (hτ : |τ| ≤ 1) :
    let D_loc := condExp (geom.Uplus i) D_star
    let lam_cut := C_ball_D + 8 * (c_star + 2 * C_geom + 1) + 1
    let C_tail := 18 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) * ((L_max : ℝ) + 1) /
      (1 - Real.exp (-1))
    opNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) * (D_star - D_loc) *
      NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc)) ≤ C_tail * Real.exp (-geom.g) := by
  have _ : True ∧ True := ⟨by have := hJA; trivial, by have := hCballD_pos; trivial⟩
  intro D_loc lam_cut C_tail
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlam_cut_pos : 0 < lam_cut := by dsimp only [lam_cut]; positivity
  have hD_loc_ns : D_loc - ((a_star : ℝ) : ℂ) • 1 =
      condExp (geom.Uplus i) (D_star - ((a_star : ℝ) : ℂ) • 1) := by
    dsimp only [D_loc]
    rw [condExp_sub, condExp_smul,
      condExp_eq_self_of_supportedOn hd0 (SupportedOn.one (geom.Uplus i))]
  have hD_loc_sh : HasAllShellWeights c_s w_s prof_B (D_loc - ((a_star : ℝ) : ℂ) • 1) := by
    rw [hD_loc_ns]
    exact fun lam hlam => SupportedOn.condExp_hasShellWeights hd0 (geom.Uplus i)
      (hD_star_sh lam hlam)
  have hexpDloc_adm : IsAdmissibleLineEvol geom (m_max + 2) (p * L_max) prof_B (max J_A 1)
      (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc)) :=
    (IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof_B_pos lam hlam).le)
      ((a_star : ℝ) : ℂ) c_s w_s hc_s_K hc_s_lev hw_s_bd hD_loc_sh hτ).mono
      (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
  have hball_Dloc : SatisfiesBallConj C_ball_D
      (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc)) :=
    hball_gen _ hexpDloc_adm
  have hexpDloc_inv : (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc))⁻¹ =
      NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc) := by
    apply Matrix.inv_eq_right_inv
    have hc : Commute (((τ : ℝ) : ℂ) • D_loc) (((-τ : ℝ) : ℂ) • D_loc) :=
      (Commute.refl _).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
    have : (((τ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ)) = 0 := by push_cast; ring
    rw [this, zero_smul, NormedSpace.exp_zero]
  rcases hD_star_sh lam_cut hlam_cut_pos with ⟨R_cut, sh_cut, hD_sum_eq, hsh_supp, hsh_bd⟩
  have hdiff_eq : D_star - D_loc =
      ∑ j : J_s, ∑ r : Fin (R_cut + 1),
        (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) := by
    have h1 : D_star - D_loc =
        (D_star - ((a_star : ℝ) : ℂ) • 1) -
          condExp (geom.Uplus i) (D_star - ((a_star : ℝ) : ℂ) • 1) := by
      rw [← hD_loc_ns]; abel
    rw [h1, hD_sum_eq, condExp_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [condExp_sum, ← Finset.sum_sub_distrib]
  let M_τ := NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc)
  have hconj_sum : M_τ * (D_star - D_loc) * M_τ⁻¹ =
      ∑ j : J_s, ∑ r : Fin (R_cut + 1),
        M_τ * (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) * M_τ⁻¹ := by
    rw [hdiff_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  change opNorm (M_τ * (D_star - D_loc) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc)) ≤ _
  rw [← hexpDloc_inv, hconj_sum]
  have hshell_tail : ∀ (j : J_s) (r : Fin (R_cut + 1)),
      opNorm (M_τ * (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) * M_τ⁻¹) ≤
        2 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) *
          Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)) *
          Real.exp (-(1 * (r.val : ℝ))) := by
    intro j r
    by_cases hsub : (Λ.filter fun y => siteDist y (c_s j) ≤ r.val) ⊆ geom.Uplus i
    · have hfix : condExp (geom.Uplus i) (sh_cut j r) = sh_cut j r :=
        condExp_eq_self_of_supportedOn hd0 (SupportedOn.mono hsub (hsh_supp j r))
      rw [hfix, sub_self, Matrix.mul_zero, Matrix.zero_mul]
      change ‖(0 : Matrix _ _ ℂ)‖ ≤ _
      rw [norm_zero]
      have := hprof_B_pos lam_cut hlam_cut_pos
      positivity
    · have hrad_ge : geom.g / 8 ≤ (r.val : ℝ) :=
        admissibleGeom_ball_not_sub_Uplus_rad_ge geom hgeom i (hc_s_Ki j) r.val hsub
      let Δ := sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)
      have hΔ_supp : SupportedOn (Λ.filter fun y => siteDist y (c_s j) ≤ r.val) Δ :=
        (hsh_supp j r).sub ((hsh_supp j r).condExp_of_supportedOn (geom.Uplus i))
      have hΔ_norm : opNorm Δ ≤
          2 * prof_B lam_cut * (J_A + 1) * Real.exp (-(lam_cut * (r.val : ℝ))) := by
        have h1 : opNorm Δ ≤ 2 * opNorm (sh_cut j r) := by
          have hce := opNorm_condExp_le hd0 (geom.Uplus i) (sh_cut j r)
          dsimp only [Δ]; unfold opNorm at hce ⊢
          linarith [norm_sub_le (sh_cut j r) (condExp (geom.Uplus i) (sh_cut j r))]
        have hw_le : w_s j ≤ J_A + 1 := hw_s_JA j
        have h2 := hsh_bd j r
        have hp_nn := (hprof_B_pos lam_cut hlam_cut_pos).le
        calc opNorm Δ ≤ 2 * (prof_B lam_cut * w_s j * Real.exp (-(lam_cut * (r.val : ℝ)))) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
          _ ≤ 2 * (prof_B lam_cut * (J_A + 1) * Real.exp (-(lam_cut * (r.val : ℝ)))) := by
              gcongr
          _ = _ := by ring
      have hball_bd := (hball_Dloc.2 (c_s j) r.val Δ hΔ_supp).1
      refine (hball_bd.trans (mul_le_mul_of_nonneg_left hΔ_norm (Real.exp_nonneg _))).trans ?_
      have hexp_cut : Real.exp (C_ball_D * (1 + (r.val : ℝ))) *
          Real.exp (-(lam_cut * (r.val : ℝ))) ≤
          Real.exp C_ball_D * Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)) *
            Real.exp (-(1 * (r.val : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [lam_cut]
        have hpos_coeff : 0 < c_star + 2 * C_geom + 1 := by positivity
        have hmul8 : (c_star + 2 * C_geom + 1) * geom.g ≤
            8 * (c_star + 2 * C_geom + 1) * (r.val : ℝ) := by
          nlinarith
        linarith
      have hp_nn := (hprof_B_pos lam_cut hlam_cut_pos).le
      calc Real.exp (C_ball_D * (1 + (r.val : ℝ))) *
            (2 * prof_B lam_cut * (J_A + 1) * Real.exp (-(lam_cut * (r.val : ℝ))))
          = (2 * prof_B lam_cut * (J_A + 1)) *
              (Real.exp (C_ball_D * (1 + (r.val : ℝ))) *
                Real.exp (-(lam_cut * (r.val : ℝ)))) := by ring
        _ ≤ (2 * prof_B lam_cut * (J_A + 1)) *
              (Real.exp C_ball_D * Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)) *
                Real.exp (-(1 * (r.val : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp_cut (by positivity)
        _ = _ := by ring
  have hJs_card : (Fintype.card J_s : ℝ) ≤ ((L_max : ℝ) + 1) * (Λ.card : ℝ) := by
    have hnat : Fintype.card J_s ≤ L_max * Λ.card := by
      have hmaps : ∀ j ∈ (Finset.univ : Finset J_s), c_s j ∈ Λ :=
        fun j _ => geom.U_sub i (geom.K_sub i (hc_s_Ki j))
      have hfib := Finset.card_eq_sum_card_fiberwise hmaps
      rw [Finset.card_univ] at hfib
      rw [hfib]
      calc ∑ x ∈ Λ, (Finset.univ.filter fun j : J_s => c_s j = x).card
          ≤ ∑ _x ∈ Λ, L_max := Finset.sum_le_sum fun x _ => hc_s_mult_L x
        _ = Λ.card * L_max := by simp
        _ = L_max * Λ.card := Nat.mul_comm _ _
    have hreal : (Fintype.card J_s : ℝ) ≤ (L_max : ℝ) * (Λ.card : ℝ) := by
      exact_mod_cast hnat
    have : (0 : ℝ) ≤ (Λ.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hΛ_card := admissibleGeom_card_le hp hcstar hCgeom geom hgeom
  have hr_geom := sum_fin_exp_neg_le zero_lt_one R_cut
  let K0 := 2 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) *
    Real.exp (-((c_star + 2 * C_geom + 1) * geom.g))
  have hK0_nn : 0 ≤ K0 := by
    have := hprof_B_pos lam_cut hlam_cut_pos
    dsimp only [K0]; positivity
  calc opNorm (∑ j : J_s, ∑ r : Fin (R_cut + 1),
          M_τ * (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) * M_τ⁻¹)
      ≤ ∑ j : J_s, ∑ r : Fin (R_cut + 1),
          opNorm (M_τ * (sh_cut j r - condExp (geom.Uplus i) (sh_cut j r)) * M_τ⁻¹) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j : J_s, ∑ r : Fin (R_cut + 1), K0 * Real.exp (-(1 * (r.val : ℝ))) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hshell_tail j r
    _ = (Fintype.card J_s : ℝ) * K0 *
          ∑ r : Fin (R_cut + 1), Real.exp (-(1 * (r.val : ℝ))) := by
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ((((L_max : ℝ) + 1) * (9 * Real.exp ((c_star + 2 * C_geom) * geom.g))) * K0) *
          (1 / (1 - Real.exp (-1))) := by
        have h1 : (Fintype.card J_s : ℝ) ≤
            ((L_max : ℝ) + 1) * (9 * Real.exp ((c_star + 2 * C_geom) * geom.g)) :=
          hJs_card.trans (mul_le_mul_of_nonneg_left hΛ_card (by positivity))
        have hsum_nn : 0 ≤ ∑ r : Fin (R_cut + 1), Real.exp (-(1 * (r.val : ℝ))) :=
          Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hK0_nn) hr_geom hsum_nn
          (by positivity)
    _ = C_tail * Real.exp (-geom.g) := by
        dsimp only [K0, C_tail]
        have hexp_g : Real.exp ((c_star + 2 * C_geom) * geom.g) *
            Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)) = Real.exp (-geom.g) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (((L_max : ℝ) + 1) * (9 * Real.exp ((c_star + 2 * C_geom) * geom.g)) *
                (2 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) *
                  Real.exp (-((c_star + 2 * C_geom + 1) * geom.g)))) *
              (1 / (1 - Real.exp (-1)))
            = (18 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) * ((L_max : ℝ) + 1) /
                (1 - Real.exp (-1))) *
              (Real.exp ((c_star + 2 * C_geom) * geom.g) *
                Real.exp (-((c_star + 2 * C_geom + 1) * geom.g))) := by ring
          _ = _ := by rw [hexp_g]

/-- Lemma 8.2 (`lem:D-moment`, uniform): for fixed model, geometry, and field/generator parameters,
there exists `C > 0` (independent of `σ ∈ (0, 1]` and of `(Λ, H, geom, A, F)`) and for each
`σ ∈ (0, 1]` a uniform `C_σ > 0` such that for any `(Λ, H, geom, A, F)` and either `A_* = A`
(`Sum.inl ()`) or a single arm `A_* = A_i` (`Sum.inr i`), there exists Hermitian `D_*` independent
of `t ∈ [0, 1]` satisfying the moment bound, and when `A_* = A_i` there exists Hermitian `D_loc`
supported on the enlarged region `geom.Uplus i` satisfying the moment bound with an additional
`+ C_σ e^{-g} |s|`. -/
theorem lem_8_2_proof (D d p R_H maxDeg R_A m_max L_max : ℕ)
    (J_H c_star C_geom J_A : ℝ)
    (hD : 1 ≤ D) (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hJH : 0 ≤ J_H) (hcstar : 0 < c_star) (hCgeom : 0 < C_geom) (hJA : 0 ≤ J_A)
    (hLoc : GoILocalityInputs D d p R_H maxDeg (m_max + 2) J_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
        ∃ C_σ : ℝ, 0 < C_σ ∧
          ∀ {Λ : Finset (Site D)} (H : LocalHamiltonian (d := d) Λ)
            (geom : ArmGeometry Λ p) (B : SiteBasis d)
            (A : ArmCanonicalField geom B R_A L_max J_A)
            (choice : Unit ⊕ Fin p)
            (mF : ℕ) (Fgens : Fin mF → ComplexCanonicalField (Λ := Λ) B),
            H.range ≤ R_H → H.strength ≤ J_H → H.maxDegree ≤ maxDeg →
            geom.IsAdmissibleGeom c_star C_geom →
            mF ≤ m_max →
            (∀ r, IsBoundedArmGen geom R_A L_max J_A (Fgens r)) →
            let F := (List.ofFn fun r => NormedSpace.exp (Fgens r).toMatrix).prod
            let Ω := psdSqrt (gibbsState H.total)
            let ρ₀ := F * gibbsState H.total * Fᴴ
            let v := A.normV
            let u := A.normU
            let w := ∑ r : Fin mF, (Fgens r).normW
            let A_star : Matrix (Config Λ d) (Config Λ d) ℂ :=
              match choice with
              | Sum.inl () => A.toMatrix
              | Sum.inr i => (A.arm i).toMatrix
            ∃ D_star : Matrix (Config Λ d) (Config Λ d) ℂ,
              D_star.IsHermitian ∧
              (∀ (t s : ℝ), 0 ≤ t → t ≤ 1 → |s| ≤ 1 →
                hsNorm (NormedSpace.exp (((s : ℝ) : ℂ) • A_star) *
                  tiltedPsi ρ₀ A.toMatrix F Ω t *
                  NormedSpace.exp (((-s : ℝ) : ℂ) • D_star)) ≤
                  Real.exp (C * σ * (v + min u (Real.sqrt (v * w))) * |s| + C_σ * v * s ^ 2)) ∧
              (∀ i : Fin p, choice = Sum.inr i →
                ∃ D_loc : Matrix (Config Λ d) (Config Λ d) ℂ,
                  D_loc.IsHermitian ∧ SupportedOn (geom.Uplus i) D_loc ∧
                  ∀ (t s : ℝ), 0 ≤ t → t ≤ 1 → |s| ≤ 1 →
                    hsNorm (NormedSpace.exp (((s : ℝ) : ℂ) • (A.arm i).toMatrix) *
                      tiltedPsi ρ₀ A.toMatrix F Ω t *
                      NormedSpace.exp (((-s : ℝ) : ℂ) • D_loc)) ≤
                      Real.exp (C * σ * (v + min u (Real.sqrt (v * w))) * |s| +
                        C_σ * v * s ^ 2 + C_σ * Real.exp (-geom.g) * |s|)) := by
  have _ := hD
  have hd0 : 0 < d := by omega
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1ehalf : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let L_cap : ℕ := p * L_max
  let M_mult : ℕ := max 1 L_cap
  let J_cap : ℝ := max J_A 1
  have hJcap_nn : 0 ≤ J_cap := by positivity
  let prof0 : ℝ → ℝ := fieldProfile D d R_A
  have hprof0_pos : ∀ lam, 0 < lam → 0 < prof0 lam := fun _ hlam => fieldProfile_pos hd0 hlam
  -- Step A: σ-independent locality & shell profiles for the `O(σ)` drift bound!
  -- 1. Conjugation of `prof0` by admissible line evolution (`Q(τ)⁻¹`, `F⁻¹`, `Q(τ)`):
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof0 hJcap_nn hprof0_pos hprof0_pos
    with ⟨_C_ball0, prof1, _hCb0, hprof1_pos, hconj1⟩
  -- 2. `(σ⁻¹ : ℂ) • erfAdH` applied to `prof0` and to `prof1`:
  rcases erfAdH_allShells hd0 hJH hLoc prof0 hprof0_pos with ⟨prof_erf0, hprof_erf0_pos, herf0⟩
  rcases erfAdH_allShells hd0 hJH hLoc prof1 hprof1_pos with ⟨prof2, hprof2_pos, herf1⟩
  -- 3. Conjugation of `prof2` by admissible line evolution (`F`, `Q(τ)`, `e^{τ A_*} J_t`):
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof2 hJcap_nn hprof0_pos hprof2_pos
    with ⟨_C_ball2, prof3, _hCb2, hprof3_pos, hconj3⟩
  -- 4. Commutator profile `[B_r_ns, Y(τ)]` (`prof0` with `prof1`), then `erfAdH`, then `Q(τ)`:
  let prof_comm : ℝ → ℝ := fun lam =>
    2 * prof0 (lam + 2) * prof1 (2 * lam + 3) / (1 - Real.exp (-1)) ^ 2
  have hprof_comm_pos : ∀ lam, 0 < lam → 0 < prof_comm lam := by
    intro lam hlam
    have h1 := hprof0_pos (lam + 2) (by linarith)
    have h2 := hprof1_pos (2 * lam + 3) (by linarith)
    dsimp only [prof_comm]; positivity
  rcases erfAdH_allShells hd0 hJH hLoc prof_comm hprof_comm_pos
    with ⟨prof_erf_comm, hprof_erf_comm_pos, herf_comm⟩
  rcases hLoc.lem_3_2_conj L_cap J_cap prof0 prof_erf_comm hJcap_nn hprof0_pos hprof_erf_comm_pos
    with ⟨_C_ball4, prof4, _hCb4, hprof4_pos, hconj4⟩
  -- 5. Display (8.1) constants at `lam = 1` for `[prof0, prof3]` and `[prof1, prof3]`:
  let C_max13 : ℝ := max (prof0 1) (max (prof1 1) (prof3 1))
  have hC_max13_pos : 0 < C_max13 :=
    lt_of_lt_of_le (hprof0_pos 1 zero_lt_one) (le_max_left _ _)
  rcases eq_8_1_shell_commutator_proof D d M_mult C_max13 1 hC_max13_pos zero_lt_one
    with ⟨C_81_left, hC81_left_pos, heq81_left⟩
  -- Assemble σ-independent constant `C`:
  let C_u : ℝ := (prof3 1 + prof_erf0 1) / (1 - Real.exp (-1))
  let C_schur : ℝ := ((M_mult : ℝ) + 1) *
    ((1 + Real.exp (-(1 / 2 : ℝ))) / (1 - Real.exp (-(1 / 2 : ℝ)))) ^ D
  let C_vw : ℝ := ((m_max : ℝ) + 1) *
    (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur)
  let C_fl : ℝ := max C_u C_vw
  let C_total : ℝ := 2 * C_81_left + C_fl + 1
  have hC_total_pos : 0 < C_total := by
    have : 0 < C_u := by
      have := hprof3_pos 1 zero_lt_one; have := hprof_erf0_pos 1 zero_lt_one
      dsimp only [C_u]; positivity
    have : 0 ≤ C_fl := le_trans this.le (le_max_left _ _)
    dsimp only [C_total]; linarith
  refine ⟨C_total, hC_total_pos, ?_⟩
  -- Step B: For each fixed `σ ∈ (0, 1]`, build `C_σ > 0`!
  intro σ hσ0 hσ1
  rcases expErfcAdH_allShells hd0 hLoc σ hσ0 hσ1 prof1 hprof1_pos
    with ⟨prof_B, hprof_B_pos, herfc_B⟩
  -- Note `D_star - a_* • 1 = hermPart (B_op - a_* • 1)` and `D_loc - a_* • 1` have profile `prof_B`,
  -- while `(B_op - D_star)` has profile `2 * prof_B`!
  let prof_BD : ℝ → ℝ := fun lam => prof_B lam + prof_B lam
  have hprof_BD_pos : ∀ lam, 0 < lam → 0 < prof_BD lam :=
    fun lam hlam => add_pos (hprof_B_pos lam hlam) (hprof_B_pos lam hlam)
  rcases hLoc.lem_3_2_conj L_cap J_cap prof_B prof_BD hJcap_nn hprof_B_pos hprof_BD_pos
    with ⟨C_ball_D, prof_K2, hCballD_pos, hprof_K2_pos, hconj_D⟩
  let C_maxD : ℝ := max (prof_B 1) (prof_K2 1)
  have hC_maxD_pos : 0 < C_maxD :=
    lt_of_lt_of_le (hprof_B_pos 1 zero_lt_one) (le_max_left _ _)
  rcases eq_8_1_shell_commutator_proof D d M_mult C_maxD 1 hC_maxD_pos zero_lt_one
    with ⟨C_81_right, hC81_right_pos, heq81_right⟩
  let lam_cut : ℝ := C_ball_D + 8 * (c_star + 2 * C_geom + 1) + 1
  have hlam_cut_pos : 0 < lam_cut := by dsimp only [lam_cut]; positivity
  let C_tail : ℝ :=
    18 * Real.exp C_ball_D * prof_B lam_cut * (J_A + 1) * ((L_max : ℝ) + 1) /
      (1 - Real.exp (-1))
  let C_σ : ℝ := max C_81_right C_tail + 1
  have hC_σ_pos : 0 < C_σ := by
    have : 0 ≤ C_81_right := hC81_right_pos.le
    have : 0 ≤ max C_81_right C_tail := le_trans this (le_max_left _ _)
    dsimp only [C_σ]; linarith
  refine ⟨C_σ, hC_σ_pos, ?_⟩
  -- Step C: Uniform proof for arbitrary `(Λ, H, geom, B, A, choice, mF, Fgens)`!
  intro Λ H geom B A choice mF Fgens hrange hstr hdeg hgeom hmF hFgens F Ω ρ₀ v u w A_star
  have hne_cfg : Nonempty (Config Λ d) := config_nonempty hd0 Λ
  have hH : H.total.IsHermitian := H.total_isHermitian
  have hA_herm : A.toMatrix.IsHermitian := armCanonicalField_isHermitian A
  have hL_le : L_max ≤ L_cap := by
    dsimp only [L_cap]
    simpa using Nat.mul_le_mul_right L_max hp
  have hJA_le : J_A ≤ J_cap := le_max_left J_A 1
  have hF_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap F :=
    (isAdmissibleLineEvol_of_boundedArmGens geom Fgens hFgens).mono
      (by omega) hL_le (fun _ _ => le_rfl) hJA_le
  rcases hF_adm.isUnit_and_inv (fun lam hlam => (hprof0_pos lam hlam).le) with ⟨hF_unit, hFinv_adm⟩
  have hΩ_unit : IsUnit Ω := @isUnit_psdSqrt_gibbsState _ _ _ hne_cfg _ hH
  have hρ₀_eq : ρ₀ = F * (Ω * Ωᴴ) * Fᴴ := by
    dsimp only [ρ₀, Ω]
    have hΩsq : psdSqrt (gibbsState H.total) * (psdSqrt (gibbsState H.total))ᴴ =
        gibbsState H.total :=
      @psdSqrt_gibbsState_mul_self _ _ _ hne_cfg _ hH
    rw [hΩsq]
  -- Extract unified shell data `(c_s, w_s, a_star)` on `J_s := ChoiceIdx A choice` for `A_star`!
  let J_s : Type := ChoiceIdx A choice
  have hA_star_data : ∃ (a_star : ℝ)
      (c_s : J_s → Site D) (w_s : J_s → ℝ),
      A_star.IsHermitian ∧
      (∀ j, ∃ k : Fin p, c_s j ∈ geom.K k) ∧
      (∀ (x : Site D) (rad : ℕ),
        (Finset.univ.filter fun j : J_s => siteDist x (c_s j) = rad).card ≤ L_cap) ∧
      (∀ j, 0 ≤ w_s j ∧ w_s j ≤ J_cap) ∧
      (∑ j : J_s, w_s j ≤ u) ∧
      (∑ j : J_s, (w_s j) ^ 2 ≤ v) ∧
      HasAllShellWeights c_s w_s prof0 (A_star - ((a_star : ℝ) : ℂ) • 1) ∧
      (∀ i : Fin p, choice = Sum.inr i →
        (∀ j, c_s j ∈ geom.K i) ∧
        (∀ x : Site D, (Finset.univ.filter fun j : J_s => c_s j = x).card ≤ L_max)) := by
    cases choice with
    | inl u0 =>
      cases u0
      refine ⟨A.totScalar, A.totCenter, A.totWeight,
        hA_herm, fun q => ⟨q.1, A.totCenter_mem_K q⟩, A.totLevel_bound,
        fun q => ⟨abs_nonneg _, (((A.arm q.1).coeff_bound q.2).trans (A.arm_coeff q.1)).trans hJA_le⟩,
        le_of_eq A.sum_totWeight, le_of_eq A.sum_totWeight_sq,
        armCanonicalField_allShells A, fun i hi => by cases hi⟩
    | inr i0 =>
      refine ⟨(A.arm i0).scalar, (A.arm i0).center, fun j => |(A.arm i0).coeff j|,
        canonicalField_isHermitian (A.arm i0),
        fun j => ⟨i0, A.arm_supp i0 j ((A.arm i0).center_mem j)⟩,
        fun x rad => (A.arm_level i0 x rad).trans hL_le,
        fun j => ⟨abs_nonneg _, (((A.arm i0).coeff_bound j).trans (A.arm_coeff i0)).trans hJA_le⟩,
        ?_, ?_,
        canonicalField_allShells (A.arm i0) (A.arm_range i0),
        fun i hi => ?_⟩
      · exact Finset.single_le_sum
          (f := fun k : Fin p => (A.arm k).normU)
          (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
          (Finset.mem_univ i0)
      · have h1 : ∑ j : Fin (A.arm i0).numStrings, |(A.arm i0).coeff j| ^ 2 = (A.arm i0).normV :=
          Finset.sum_congr rfl fun j _ => sq_abs _
        change ∑ j : Fin (A.arm i0).numStrings, |(A.arm i0).coeff j| ^ 2 ≤ v
        rw [h1]
        exact Finset.single_le_sum
          (f := fun k : Fin p => (A.arm k).normV)
          (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          (Finset.mem_univ i0)
      · injection hi with h_eq
        subst h_eq
        exact ⟨fun j => A.arm_supp i0 j ((A.arm i0).center_mem j),
          mult_le_of_level_bound (A.arm_level i0)⟩
  rcases hA_star_data with ⟨a_star, c_s, w_s, hA_star_herm, hc_s_K, hc_s_lev,
    hw_s_bd, hw_s_sumU, hw_s_sumV, hA_star_sh, hA_star_arm⟩
  have hw_s_nn : ∀ j, 0 ≤ w_s j := fun j => (hw_s_bd j).1
  have hc_s_mult : ∀ x : Site D, (Finset.univ.filter fun j : J_s => c_s j = x).card ≤ M_mult :=
    fun x => (mult_le_of_level_bound hc_s_lev x).trans (le_max_right 1 L_cap)
  have hAtot_mult : ∀ x : Site D,
      (Finset.univ.filter fun q : ArmFieldIdx A => A.totCenter q = x).card ≤ M_mult :=
    fun x => (mult_le_of_level_bound A.totLevel_bound x).trans (le_max_right 1 L_cap)
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_nn : 0 ≤ w := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Construct `G`, `L`, `B_op`, `D_star`:
  let A_ns := A_star - ((a_star : ℝ) : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ)
  let G := F⁻¹ * A_star * F
  let G_ns := F⁻¹ * A_ns * F
  let L := erfAdH hH σ G
  let B_op := Ω⁻¹ * (G - L) * Ω
  let D_star := hermPart B_op
  have hF_inv_mul : F⁻¹ * F = 1 :=
    Matrix.nonsing_inv_mul F ((Matrix.isUnit_iff_isUnit_det F).mp hF_unit)
  have hG_decomp : G = ((a_star : ℝ) : ℂ) • 1 + G_ns := by
    dsimp only [G, G_ns, A_ns]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hF_inv_mul, add_sub_cancel]
  have herf_add : ∀ X : Matrix (Config Λ d) (Config Λ d) ℂ,
      erfAdH hH σ (((a_star : ℝ) : ℂ) • 1 + X) = erfAdH hH σ X := by
    intro X
    have h1 : erfAdH hH σ (((a_star : ℝ) : ℂ) • 1 + X) =
        ((a_star : ℝ) : ℂ) • erfAdH hH σ 1 + erfAdH hH σ X := by
      unfold erfAdH; rw [spectralMult_add, spectralMult_smul]
    rw [h1, erfAdH_one_eq_zero, smul_zero, zero_add]
  have hL_eq_ns : L = erfAdH hH σ G_ns := by
    dsimp only [L]
    rw [hG_decomp, herf_add]
  have hB_eq_erfc : B_op = expErfcAdH hH σ G :=
    @omega_inv_conj_eq_expErfcAdH _ _ _ hne_cfg _ hH σ G
  have hB_decomp : B_op - ((a_star : ℝ) : ℂ) • 1 = expErfcAdH hH σ G_ns := by
    have hexp_add : expErfcAdH hH σ (((a_star : ℝ) : ℂ) • 1 + G_ns) =
        ((a_star : ℝ) : ℂ) • expErfcAdH hH σ 1 + expErfcAdH hH σ G_ns := by
      unfold expErfcAdH; rw [spectralMult_add, spectralMult_smul]
    rw [hB_eq_erfc, hG_decomp, hexp_add, expErfcAdH_one_eq_one, add_sub_cancel_left]
  have hG_ns_sh : HasAllShellWeights c_s w_s prof1 G_ns := by
    have hFinv_inv : (F⁻¹)⁻¹ = F := Matrix.inv_eq_right_inv hF_inv_mul
    have hG_ns_eq : G_ns = F⁻¹ * A_ns * (F⁻¹)⁻¹ := by
      dsimp only [G_ns]; rw [hFinv_inv]
    rw [hG_ns_eq]
    exact (hconj1 geom c_s w_s A_ns F⁻¹ hFinv_adm).2 hA_star_sh
  have hL_inv_sh : HasAllShellWeights c_s w_s prof2 (((σ⁻¹ : ℝ) : ℂ) • L) := by
    rw [hL_eq_ns]
    exact herf1 H hrange hstr hdeg c_s w_s hw_s_nn hσ0 hσ1 G_ns hG_ns_sh
  have hB_ns_sh : HasAllShellWeights c_s w_s prof_B (B_op - ((a_star : ℝ) : ℂ) • 1) := by
    rw [hB_decomp]
    exact herfc_B H hrange hstr hdeg c_s w_s hw_s_nn G_ns hG_ns_sh
  have hD_star_ns_eq : D_star - ((a_star : ℝ) : ℂ) • 1 =
      hermPart (B_op - ((a_star : ℝ) : ℂ) • 1) := by
    dsimp only [D_star]
    rw [hermPart_sub, hermPart_real_smul_one]
  have hD_star_sh : HasAllShellWeights c_s w_s prof_B (D_star - ((a_star : ℝ) : ℂ) • 1) := by
    rw [hD_star_ns_eq]
    exact fun lam hlam => (hB_ns_sh lam hlam).hermPart hw_s_nn (hprof_B_pos lam hlam).le
  have hBD_sh : HasAllShellWeights c_s w_s prof_BD (B_op - D_star) := by
    have heq : B_op - D_star =
        (B_op - ((a_star : ℝ) : ℂ) • 1) - (D_star - ((a_star : ℝ) : ℂ) • 1) := by abel
    rw [heq]
    intro lam hlam
    exact (hB_ns_sh lam hlam).sub hw_s_nn (hprof_B_pos lam hlam).le (hprof_B_pos lam hlam).le
      (hD_star_sh lam hlam)
  -- Step C.1: Prove the uniform `O(σ)` bound on `F * L * F⁻¹ - erfAdH hH σ A_star`!
  have hFLF_diff : opNorm (F * L * F⁻¹ - erfAdH hH σ A_star) ≤
      C_fl * σ * min u (Real.sqrt (v * w)) := by
    have hA_erf_eq : erfAdH hH σ A_star = erfAdH hH σ A_ns := by
      have hAd : A_star = ((a_star : ℝ) : ℂ) • 1 + A_ns := by dsimp only [A_ns]; abel
      conv_lhs => rw [hAd]
      exact herf_add A_ns
    -- Bound 1 (`≤ C_u * σ * u`):
    have hbd_u : opNorm (F * L * F⁻¹ - erfAdH hH σ A_star) ≤ C_u * σ * u := by
      have hFLF_inv_sh : HasAllShellWeights c_s w_s prof3
          (((σ⁻¹ : ℝ) : ℂ) • (F * L * F⁻¹)) := by
        have hsm : ((σ⁻¹ : ℝ) : ℂ) • (F * L * F⁻¹) =
            F * (((σ⁻¹ : ℝ) : ℂ) • L) * F⁻¹ := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
        rw [hsm]
        exact (hconj3 geom c_s w_s (((σ⁻¹ : ℝ) : ℂ) • L) F hF_adm).2 hL_inv_sh
      have herfA_inv_sh : HasAllShellWeights c_s w_s prof_erf0
          (((σ⁻¹ : ℝ) : ℂ) • erfAdH hH σ A_star) := by
        rw [hA_erf_eq]
        exact herf0 H hrange hstr hdeg c_s w_s hw_s_nn hσ0 hσ1 A_ns hA_star_sh
      have hsum_sh : HasShellWeights c_s w_s (prof3 1 + prof_erf0 1) 1
          (((σ⁻¹ : ℝ) : ℂ) • (F * L * F⁻¹ - erfAdH hH σ A_star)) := by
        rw [smul_sub]
        exact (hFLF_inv_sh 1 zero_lt_one).sub hw_s_nn (hprof3_pos 1 zero_lt_one).le
          (hprof_erf0_pos 1 zero_lt_one).le (herfA_inv_sh 1 zero_lt_one)
      have hnorm_inv := hsum_sh.opNorm_le_sum_weights hw_s_nn
        (by linarith [hprof3_pos 1 zero_lt_one, hprof_erf0_pos 1 zero_lt_one]) zero_lt_one
      have hrecover : F * L * F⁻¹ - erfAdH hH σ A_star =
          ((σ : ℝ) : ℂ) • (((σ⁻¹ : ℝ) : ℂ) • (F * L * F⁻¹ - erfAdH hH σ A_star)) := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ0.ne', Complex.ofReal_one, one_smul]
      conv_lhs => rw [hrecover]
      unfold opNorm at hnorm_inv ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      have hCu_nn : 0 ≤ C_u := by
        have := hprof3_pos 1 zero_lt_one; have := hprof_erf0_pos 1 zero_lt_one
        dsimp only [C_u]; positivity
      calc σ * ‖((σ⁻¹ : ℝ) : ℂ) • (F * L * F⁻¹ - erfAdH hH σ A_star)‖
          ≤ σ * (((prof3 1 + prof_erf0 1) / (1 - Real.exp (-1))) * ∑ j : J_s, w_s j) :=
            mul_le_mul_of_nonneg_left hnorm_inv hσ0.le
        _ ≤ σ * (C_u * u) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hw_s_sumU hCu_nn) hσ0.le
        _ = C_u * σ * u := by ring
    -- Bound 2 (`≤ C_vw * σ * √(v * w)`):
    have hbd_vw : opNorm (F * L * F⁻¹ - erfAdH hH σ A_star) ≤
        C_vw * σ * Real.sqrt (v * w) := by
      let PPre : ∀ k : ℕ, k ≤ mF → Matrix (Config Λ d) (Config Λ d) ℂ := fun k hk =>
        (List.ofFn fun i : Fin k =>
          NormedSpace.exp (Fgens ⟨i.val, i.isLt.trans_le hk⟩).toMatrix).prod
      have hPPre_adm : ∀ (k : ℕ) (hk : k ≤ mF),
          IsAdmissibleLineEvol geom k L_cap prof0 J_cap (PPre k hk) :=
        fun k hk => (isAdmissibleLineEvol_prefix geom Fgens hFgens k hk).mono
          le_rfl hL_le (fun _ _ => le_rfl) hJA_le
      let T_step : ∀ k : ℕ, k ≤ mF → Matrix (Config Λ d) (Config Λ d) ℂ := fun k hk =>
        PPre k hk * erfAdH hH σ ((PPre k hk)⁻¹ * A_ns * PPre k hk) * (PPre k hk)⁻¹
      have hT0 : T_step 0 (Nat.zero_le mF) = erfAdH hH σ A_star := by
        have hP0 : PPre 0 (Nat.zero_le mF) = 1 := by simp [PPre]
        have h1_inv : (1 : Matrix (Config Λ d) (Config Λ d) ℂ)⁻¹ = 1 :=
          Matrix.inv_eq_right_inv (Matrix.mul_one 1)
        dsimp only [T_step]
        rw [hP0, h1_inv, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
          hA_erf_eq]
      have hTmF : T_step mF le_rfl = F * L * F⁻¹ := by
        have hPmF : PPre mF le_rfl = F := rfl
        dsimp only [T_step]
        rw [hPmF, ← hL_eq_ns]
      have htele : F * L * F⁻¹ - erfAdH hH σ A_star =
          ∑ r : Fin mF, (T_step (r.val + 1) r.isLt - T_step r.val r.isLt.le) := by
        rw [← hTmF, ← hT0]
        exact (sum_fin_sub_telescope mF T_step).symm
      have hstep_bd : ∀ r : Fin mF,
          opNorm (T_step (r.val + 1) r.isLt - T_step r.val r.isLt.le) ≤
            (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur) * σ *
              Real.sqrt ((Fgens r).normW) * Real.sqrt v := by
        intro r
        have hPnext_eq : PPre (r.val + 1) r.isLt =
            PPre r.val r.isLt.le * NormedSpace.exp (Fgens r).toMatrix := by
          dsimp only [PPre]
          have hlist : (List.ofFn fun i : Fin (r.val + 1) =>
              NormedSpace.exp (Fgens ⟨i.val, i.isLt.trans_le r.isLt⟩).toMatrix) =
              (List.ofFn fun i : Fin r.val =>
                NormedSpace.exp (Fgens ⟨i.val, i.isLt.trans_le r.isLt.le⟩).toMatrix) ++
              [NormedSpace.exp (Fgens r).toMatrix] := by
            refine List.ext_getElem (by simp) fun k hk₁ _ => ?_
            simp only [List.getElem_ofFn]
            by_cases hkr : k < r.val
            · rw [List.getElem_append_left (by simpa using hkr), List.getElem_ofFn]
            · have hkeq : k = r.val := by simp at hk₁; omega
              subst k
              rw [List.getElem_append_right (by simp)]
              simp
          rw [hlist, List.prod_append, List.prod_singleton]
        dsimp only [T_step]
        rw [hPnext_eq]
        exact lem_8_2_telescope_step hH geom c_s w_s hw_s_nn hc_s_mult hw_s_sumV
          hσ0 hσ1 hrange hstr hdeg hL_le hJA_le hprof0_pos hprof1_pos hprof4_pos
          (fun c w X M hM => (hconj1 geom c w X M hM).2)
          (fun c w hw X hX => herf1 H hrange hstr hdeg c w hw hσ0 hσ1 X hX)
          (fun c w X M hM => (hconj3 geom c w X M hM).2)
          (fun c w hw X hX => herf_comm H hrange hstr hdeg c w hw hσ0 hσ1 X hX)
          (fun c w X M hM => (hconj4 geom c w X M hM).2)
          hC81_left_pos
          (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) (le_max_right _ _))
          (fun c₁ b c₂ c X Y hb hc hm1 hm2 h1 h2 => heq81_left c₁ b c₂ c X Y hb hc hm1 hm2 h1 h2)
          A_ns hA_star_sh (r.isLt.trans_le hmF) (PPre r.val r.isLt.le)
          (hPPre_adm r.val r.isLt.le) (Fgens r) (hFgens r)
      -- Sum `hstep_bd r` over `r : Fin mF` and apply Cauchy–Schwarz:
      rw [htele]
      have hsum_sqrt : ∑ r : Fin mF, Real.sqrt ((Fgens r).normW) ≤
          ((m_max : ℝ) + 1) * Real.sqrt w := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin mF))
          (fun _ => (1 : ℝ)) (fun r => Real.sqrt ((Fgens r).normW))
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs
        have hsq_w : ∑ r : Fin mF, (Real.sqrt ((Fgens r).normW)) ^ 2 = w := by
          refine Finset.sum_congr rfl fun r _ => Real.sq_sqrt ?_
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [hsq_w] at hcs
        have hm_le : (mF : ℝ) ≤ ((m_max : ℝ) + 1) ^ 2 := by
          have h1 : (mF : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hmF
          nlinarith
        have hcs' : (∑ r : Fin mF, Real.sqrt ((Fgens r).normW)) ^ 2 ≤
            (((m_max : ℝ) + 1) * Real.sqrt w) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hw_nn]
          exact hcs.trans (mul_le_mul_of_nonneg_right hm_le hw_nn)
        exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          (by positivity)).mp hcs'
      let K_step := (C_81_left + (prof4 1 / (1 - Real.exp (-1))) * C_schur) * σ
      have hK_nn : 0 ≤ K_step := by
        have := hprof4_pos 1 zero_lt_one
        dsimp only [K_step, C_schur]; positivity
      calc opNorm (∑ r : Fin mF, (T_step (r.val + 1) r.isLt - T_step r.val r.isLt.le))
          ≤ ∑ r : Fin mF, opNorm (T_step (r.val + 1) r.isLt - T_step r.val r.isLt.le) :=
            norm_sum_le _ _
        _ ≤ ∑ r : Fin mF, K_step * Real.sqrt ((Fgens r).normW) * Real.sqrt v :=
            Finset.sum_le_sum fun r _ => hstep_bd r
        _ = K_step * (∑ r : Fin mF, Real.sqrt ((Fgens r).normW)) * Real.sqrt v := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ K_step * (((m_max : ℝ) + 1) * Real.sqrt w) * Real.sqrt v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_sqrt hK_nn)
              (Real.sqrt_nonneg v)
        _ = (K_step * ((m_max : ℝ) + 1)) * (Real.sqrt w * Real.sqrt v) := by ring
        _ = C_vw * σ * Real.sqrt (v * w) := by
            rw [← Real.sqrt_mul hw_nn v, mul_comm w v]
            dsimp only [C_vw, K_step]; ring
    rcases le_total u (Real.sqrt (v * w)) with hmin | hmin
    · rw [min_eq_left hmin]
      refine hbd_u.trans ?_
      have hu_nn : 0 ≤ u :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C_u C_vw) hσ0.le) hu_nn
    · rw [min_eq_right hmin]
      refine hbd_vw.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C_u C_vw) hσ0.le) (Real.sqrt_nonneg _)
  -- Step C.2: Left drift bound `opNorm (hermPart (e^{τ A_*} J_t L J_t⁻¹ e^{-τ A_*})) ≤ C_total * σ * (v + min u √(v w))`!
  have hF_adm_m : IsAdmissibleLineEvol geom m_max L_cap prof0 J_cap F :=
    (isAdmissibleLineEvol_of_boundedArmGens geom Fgens hFgens).mono
      hmF hL_le (fun _ _ => le_rfl) hJA_le
  have hleft_drift : ∀ (t τ : ℝ), 0 ≤ t → t ≤ 1 → |τ| ≤ 1 →
      opNorm (hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) *
        tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹ *
        NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star))) ≤
        C_total * σ * (v + min u (Real.sqrt (v * w))) := by
    intro t τ ht0 ht1 hτ
    -- Move 1: `e^{(t/2) A} (F L F⁻¹) e^{-(t/2) A} - F L F⁻¹` has norm `≤ C_81_left * σ * v`!
    have hmove_t : opNorm (tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹ -
        F * L * F⁻¹) ≤ C_81_left * σ * v := by
      have hJt_conj : NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A.toMatrix)) * (F * L * F⁻¹) *
          NormedSpace.exp ((((-(t / 2) : ℝ) : ℂ) • A.toMatrix)) =
          tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹ := by
        dsimp only [tiltedJ]
        have hexp_inv : (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A.toMatrix)) * F)⁻¹ =
            F⁻¹ * NormedSpace.exp ((((-(t / 2) : ℝ) : ℂ) • A.toMatrix)) := by
          apply Matrix.inv_eq_right_inv
          have hc : Commute ((((t / 2 : ℝ) : ℂ) • A.toMatrix))
              ((((-(t / 2) : ℝ) : ℂ) • A.toMatrix)) :=
            (Commute.refl _).smul_left _ |>.smul_right _
          calc (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A.toMatrix)) * F) *
                (F⁻¹ * NormedSpace.exp ((((-(t / 2) : ℝ) : ℂ) • A.toMatrix)))
              = NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A.toMatrix)) * (F * F⁻¹) *
                  NormedSpace.exp ((((-(t / 2) : ℝ) : ℂ) • A.toMatrix)) := by
                simp only [Matrix.mul_assoc]
            _ = 1 := by
                rw [Matrix.mul_nonsing_inv F ((Matrix.isUnit_iff_isUnit_det F).mp hF_unit),
                  Matrix.mul_one, ← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
                have : (((t / 2 : ℝ) : ℂ) + ((-(t / 2) : ℝ) : ℂ)) = 0 := by push_cast; ring
                rw [this, zero_smul, NormedSpace.exp_zero]
        rw [hexp_inv]; simp only [Matrix.mul_assoc]
      rw [← hJt_conj]
      have ht_half : |t / 2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      refine (lem_8_2_exp_conj_diff_le A.toMatrix (F * L * F⁻¹) ((A.totScalar : ℝ) : ℂ)
        (t / 2) fun s hs_le => ?_).trans (mul_le_of_le_one_right (by positivity) ht_half)
      have hs1 : |s| ≤ 1 := hs_le.trans ht_half
      have hexpA_adm : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
          (NormedSpace.exp (((s : ℝ) : ℂ) • A.toMatrix)) :=
        IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
          ((A.totScalar : ℝ) : ℂ) A.totCenter A.totWeight
          (fun q => ⟨q.1, A.totCenter_mem_K q⟩) A.totLevel_bound
          (fun q => ⟨abs_nonneg _,
            (((A.arm q.1).coeff_bound q.2).trans (A.arm_coeff q.1)).trans hJA_le⟩)
          (armCanonicalField_allShells A) hs1
      let Ms := NormedSpace.exp (((s : ℝ) : ℂ) • A.toMatrix) * F
      have hMs_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap Ms :=
        (hexpA_adm.mul hF_adm_m).mono (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
      have hMs_inv : Ms⁻¹ = F⁻¹ * NormedSpace.exp (((-s : ℝ) : ℂ) • A.toMatrix) := by
        apply Matrix.inv_eq_right_inv
        dsimp only [Ms]
        have hc : Commute (((s : ℝ) : ℂ) • A.toMatrix) (((-s : ℝ) : ℂ) • A.toMatrix) :=
          (Commute.refl _).smul_left _ |>.smul_right _
        calc (NormedSpace.exp (((s : ℝ) : ℂ) • A.toMatrix) * F) *
              (F⁻¹ * NormedSpace.exp (((-s : ℝ) : ℂ) • A.toMatrix))
            = NormedSpace.exp (((s : ℝ) : ℂ) • A.toMatrix) * (F * F⁻¹) *
                NormedSpace.exp (((-s : ℝ) : ℂ) • A.toMatrix) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.mul_nonsing_inv F ((Matrix.isUnit_iff_isUnit_det F).mp hF_unit),
                Matrix.mul_one, ← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
              have : (((s : ℝ) : ℂ) + ((-s : ℝ) : ℂ)) = 0 := by push_cast; ring
              rw [this, zero_smul, NormedSpace.exp_zero]
      let ψ_inv := Ms * (((σ⁻¹ : ℝ) : ℂ) • L) * Ms⁻¹
      have hψ_scale : NormedSpace.exp (((s : ℝ) : ℂ) • A.toMatrix) * (F * L * F⁻¹) *
          NormedSpace.exp (((-s : ℝ) : ℂ) • A.toMatrix) = ((σ : ℝ) : ℂ) • ψ_inv := by
        dsimp only [ψ_inv, Ms]
        rw [hMs_inv]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hσ0.ne', Complex.ofReal_one, one_smul, Matrix.mul_assoc]
      have hψ_inv_sh : HasAllShellWeights c_s w_s prof3 ψ_inv :=
        (hconj3 geom c_s w_s (((σ⁻¹ : ℝ) : ℂ) • L) Ms hMs_adm).2 hL_inv_sh
      let Atot_ns := A.toMatrix - ((A.totScalar : ℝ) : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ)
      rw [hψ_scale]
      have hcomm_sm : Atot_ns * (((σ : ℝ) : ℂ) • ψ_inv) - (((σ : ℝ) : ℂ) • ψ_inv) * Atot_ns =
          ((σ : ℝ) : ℂ) • (Atot_ns * ψ_inv - ψ_inv * Atot_ns) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      change opNorm (Atot_ns * (((σ : ℝ) : ℂ) • ψ_inv) - (((σ : ℝ) : ℂ) • ψ_inv) * Atot_ns) ≤ _
      rw [hcomm_sm]
      have hsh1 : HasShellWeights A.totCenter A.totWeight C_max13 1 Atot_ns :=
        (armCanonicalField_allShells A 1 zero_lt_one).mono_const (fun _ => abs_nonneg _)
          (le_max_left _ _)
      have hsh2 : HasShellWeights c_s w_s C_max13 1 ψ_inv :=
        (hψ_inv_sh 1 zero_lt_one).mono_const hw_s_nn
          (le_trans (le_max_right _ _) (le_max_right _ _))
      have h81 := heq81_left A.totCenter A.totWeight c_s w_s Atot_ns ψ_inv
        (fun _ => abs_nonneg _) hw_s_nn hAtot_mult hc_s_mult hsh1 hsh2
      rw [A.sum_totWeight_sq] at h81
      unfold opNorm at h81 ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      have hsqV : Real.sqrt (∑ k : J_s, (w_s k) ^ 2) ≤ Real.sqrt v :=
        Real.sqrt_le_sqrt hw_s_sumV
      calc σ * ‖Atot_ns * ψ_inv - ψ_inv * Atot_ns‖
          ≤ σ * (C_81_left * Real.sqrt v * Real.sqrt (∑ k : J_s, (w_s k) ^ 2)) :=
            mul_le_mul_of_nonneg_left h81 hσ0.le
        _ ≤ σ * (C_81_left * Real.sqrt v * Real.sqrt v) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqV (by positivity)) hσ0.le
        _ = C_81_left * σ * v := by rw [mul_assoc C_81_left, Real.mul_self_sqrt hv_nn]; ring
    -- Move 2: `e^{τ A_*} (J_t L J_t⁻¹) e^{-τ A_*} - J_t L J_t⁻¹` has norm `≤ C_81_left * σ * v`!
    have hmove_τ : opNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) *
        (tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹) *
        NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star) -
        (tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹)) ≤ C_81_left * σ * v := by
      let JLJ := tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹
      refine (lem_8_2_exp_conj_diff_le A_star JLJ ((a_star : ℝ) : ℂ) τ fun s hs_le => ?_).trans
        (mul_le_of_le_one_right (by positivity) hτ)
      have hs1 : |s| ≤ 1 := hs_le.trans hτ
      have hexpAs_adm : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
          (NormedSpace.exp (((s : ℝ) : ℂ) • A_star)) :=
        IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
          ((a_star : ℝ) : ℂ) c_s w_s hc_s_K hc_s_lev hw_s_bd hA_star_sh hs1
      have hexpAt_adm : IsAdmissibleLineEvol geom 1 L_cap prof0 J_cap
          (NormedSpace.exp ((((t / 2 : ℝ) : ℂ) • A.toMatrix))) :=
        IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof0_pos lam hlam).le)
          ((A.totScalar : ℝ) : ℂ) A.totCenter A.totWeight
          (fun q => ⟨q.1, A.totCenter_mem_K q⟩) A.totLevel_bound
          (fun q => ⟨abs_nonneg _,
            (((A.arm q.1).coeff_bound q.2).trans (A.arm_coeff q.1)).trans hJA_le⟩)
          (armCanonicalField_allShells A)
          (by rw [abs_of_nonneg (by linarith)]; linarith)
      let Ms := NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * tiltedJ A.toMatrix F t
      have hMs_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof0 J_cap Ms := by
        dsimp only [Ms, tiltedJ]
        exact (hexpAs_adm.mul (hexpAt_adm.mul hF_adm_m)).mono
          (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
      have hMs_inv : Ms⁻¹ =
          (tiltedJ A.toMatrix F t)⁻¹ * NormedSpace.exp (((-s : ℝ) : ℂ) • A_star) := by
        apply Matrix.inv_eq_right_inv
        dsimp only [Ms]
        have hJt_u : IsUnit (tiltedJ A.toMatrix F t) := (Matrix.isUnit_exp _).mul hF_unit
        have hc : Commute (((s : ℝ) : ℂ) • A_star) (((-s : ℝ) : ℂ) • A_star) :=
          (Commute.refl _).smul_left _ |>.smul_right _
        calc (NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * tiltedJ A.toMatrix F t) *
              ((tiltedJ A.toMatrix F t)⁻¹ * NormedSpace.exp (((-s : ℝ) : ℂ) • A_star))
            = NormedSpace.exp (((s : ℝ) : ℂ) • A_star) *
                (tiltedJ A.toMatrix F t * (tiltedJ A.toMatrix F t)⁻¹) *
                NormedSpace.exp (((-s : ℝ) : ℂ) • A_star) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJt_u),
                Matrix.mul_one, ← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
              have : (((s : ℝ) : ℂ) + ((-s : ℝ) : ℂ)) = 0 := by push_cast; ring
              rw [this, zero_smul, NormedSpace.exp_zero]
      let ξ_inv := Ms * (((σ⁻¹ : ℝ) : ℂ) • L) * Ms⁻¹
      have hξ_scale : NormedSpace.exp (((s : ℝ) : ℂ) • A_star) * JLJ *
          NormedSpace.exp (((-s : ℝ) : ℂ) • A_star) = ((σ : ℝ) : ℂ) • ξ_inv := by
        dsimp only [ξ_inv, JLJ, Ms]
        rw [hMs_inv]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hσ0.ne', Complex.ofReal_one, one_smul, Matrix.mul_assoc]
      have hξ_inv_sh : HasAllShellWeights c_s w_s prof3 ξ_inv :=
        (hconj3 geom c_s w_s (((σ⁻¹ : ℝ) : ℂ) • L) Ms hMs_adm).2 hL_inv_sh
      rw [hξ_scale]
      have hcomm_sm : A_ns * (((σ : ℝ) : ℂ) • ξ_inv) - (((σ : ℝ) : ℂ) • ξ_inv) * A_ns =
          ((σ : ℝ) : ℂ) • (A_ns * ξ_inv - ξ_inv * A_ns) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      change opNorm (A_ns * (((σ : ℝ) : ℂ) • ξ_inv) - (((σ : ℝ) : ℂ) • ξ_inv) * A_ns) ≤ _
      rw [hcomm_sm]
      have hsh1 : HasShellWeights c_s w_s C_max13 1 A_ns :=
        (hA_star_sh 1 zero_lt_one).mono_const hw_s_nn (le_max_left _ _)
      have hsh2 : HasShellWeights c_s w_s C_max13 1 ξ_inv :=
        (hξ_inv_sh 1 zero_lt_one).mono_const hw_s_nn
          (le_trans (le_max_right _ _) (le_max_right _ _))
      have h81 := heq81_left c_s w_s c_s w_s A_ns ξ_inv hw_s_nn hw_s_nn
        hc_s_mult hc_s_mult hsh1 hsh2
      unfold opNorm at h81 ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      have hsqV : Real.sqrt (∑ k : J_s, (w_s k) ^ 2) ≤ Real.sqrt v :=
        Real.sqrt_le_sqrt hw_s_sumV
      calc σ * ‖A_ns * ξ_inv - ξ_inv * A_ns‖
          ≤ σ * (C_81_left * Real.sqrt (∑ k : J_s, (w_s k) ^ 2) *
              Real.sqrt (∑ k : J_s, (w_s k) ^ 2)) :=
            mul_le_mul_of_nonneg_left h81 hσ0.le
        _ ≤ σ * (C_81_left * Real.sqrt v * Real.sqrt v) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hsqV hC81_left_pos.le) hsqV
                (Real.sqrt_nonneg _) (by positivity))
              hσ0.le
        _ = C_81_left * σ * v := by rw [mul_assoc C_81_left, Real.mul_self_sqrt hv_nn]; ring
    -- Combine Move 1, Move 2, `hFLF_diff`, and `hermPart (erfAdH hH σ A_star) = 0`:
    let K1_τ := NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) *
      tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹ *
      NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star)
    have hherm_eq : hermPart K1_τ = hermPart (K1_τ - erfAdH hH σ A_star) := by
      rw [hermPart_sub, hermPart_erfAdH_of_isHermitian hH σ hA_star_herm, sub_zero]
    change opNorm (hermPart K1_τ) ≤ _
    rw [hherm_eq]
    refine (opNorm_hermPart_le _).trans ?_
    have hsplit : K1_τ - erfAdH hH σ A_star =
        (NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) *
          (tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹) *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star) -
          (tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹)) +
        (tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹ - F * L * F⁻¹) +
        (F * L * F⁻¹ - erfAdH hH σ A_star) := by
      dsimp only [K1_τ]; simp only [Matrix.mul_assoc]; abel
    rw [hsplit]
    unfold opNorm at hmove_t hmove_τ hFLF_diff ⊢
    have htri : ‖(NormedSpace.exp (((τ : ℝ) : ℂ) • A_star) *
          (tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹) *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • A_star) -
          (tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹)) +
        (tiltedJ A.toMatrix F t * L * (tiltedJ A.toMatrix F t)⁻¹ - F * L * F⁻¹) +
        (F * L * F⁻¹ - erfAdH hH σ A_star)‖ ≤
        C_81_left * σ * v + C_81_left * σ * v +
          C_fl * σ * min u (Real.sqrt (v * w)) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hmove_τ hmove_t)) hFLF_diff)
    refine htri.trans ?_
    have hmin_nn : 0 ≤ min u (Real.sqrt (v * w)) :=
      le_min (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.sqrt_nonneg _)
    dsimp only [C_total]
    calc C_81_left * σ * v + C_81_left * σ * v + C_fl * σ * min u (Real.sqrt (v * w))
        = σ * (2 * C_81_left * v + C_fl * min u (Real.sqrt (v * w))) := by ring
      _ ≤ σ * ((2 * C_81_left + C_fl + 1) * (v + min u (Real.sqrt (v * w)))) :=
          mul_le_mul_of_nonneg_left (by
            have hCfl_nn : 0 ≤ C_fl := by
              have : 0 < C_u := by
                have := hprof3_pos 1 zero_lt_one; have := hprof_erf0_pos 1 zero_lt_one
                dsimp only [C_u]; positivity
              exact le_trans this.le (le_max_left _ _)
            nlinarith) hσ0.le
      _ = (2 * C_81_left + C_fl + 1) * σ * (v + min u (Real.sqrt (v * w))) := by ring
  -- Step C.3: Unified `O(C_σ * v * |τ|)` bound on `hermPart (e^{τ D_mat} (B_op - D_star) e^{-τ D_mat})`
  -- for ANY `D_mat` such that `D_mat - a_* • 1` has `HasAllShellWeights c_s w_s prof_B`!
  have hright_core : ∀ (D_mat : Matrix (Config Λ d) (Config Λ d) ℂ),
      HasAllShellWeights c_s w_s prof_B (D_mat - ((a_star : ℝ) : ℂ) • 1) →
      ∀ τ : ℝ, |τ| ≤ 1 →
        opNorm (hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • D_mat) *
          (B_op - D_star) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat))) ≤
          2 * C_σ * v * |τ| := by
    intro D_mat hD_sh τ hτ
    have hmvt := lem_8_2_exp_conj_diff_le D_mat (B_op - D_star) ((a_star : ℝ) : ℂ) τ fun s hs_le => by
      have hs1 : |s| ≤ 1 := hs_le.trans hτ
      have hexpD_adm : IsAdmissibleLineEvol geom (m_max + 2) L_cap prof_B J_cap
          (NormedSpace.exp (((s : ℝ) : ℂ) • D_mat)) :=
        (IsAdmissibleLineEvol.single_exp (fun lam hlam => (hprof_B_pos lam hlam).le)
          ((a_star : ℝ) : ℂ) c_s w_s hc_s_K hc_s_lev hw_s_bd hD_sh hs1).mono
          (by omega) le_rfl (fun _ _ => le_rfl) le_rfl
      have hexpD_inv : (NormedSpace.exp (((s : ℝ) : ℂ) • D_mat))⁻¹ =
          NormedSpace.exp (((-s : ℝ) : ℂ) • D_mat) := by
        apply Matrix.inv_eq_right_inv
        have hc : Commute (((s : ℝ) : ℂ) • D_mat) (((-s : ℝ) : ℂ) • D_mat) :=
          (Commute.refl _).smul_left _ |>.smul_right _
        rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
        have : (((s : ℝ) : ℂ) + ((-s : ℝ) : ℂ)) = 0 := by push_cast; ring
        rw [this, zero_smul, NormedSpace.exp_zero]
      let η_s := NormedSpace.exp (((s : ℝ) : ℂ) • D_mat) * (B_op - D_star) *
        NormedSpace.exp (((-s : ℝ) : ℂ) • D_mat)
      have hη_sh : HasAllShellWeights c_s w_s prof_K2 η_s := by
        dsimp only [η_s]
        rw [← hexpD_inv]
        exact (hconj_D geom c_s w_s (B_op - D_star) _ hexpD_adm).2 hBD_sh
      let D_ns := D_mat - ((a_star : ℝ) : ℂ) • (1 : Matrix (Config Λ d) (Config Λ d) ℂ)
      have hsh1 : HasShellWeights c_s w_s C_maxD 1 D_ns :=
        (hD_sh 1 zero_lt_one).mono_const hw_s_nn (le_max_left _ _)
      have hsh2 : HasShellWeights c_s w_s C_maxD 1 η_s :=
        (hη_sh 1 zero_lt_one).mono_const hw_s_nn (le_max_right _ _)
      have h81 := heq81_right c_s w_s c_s w_s D_ns η_s hw_s_nn hw_s_nn
        hc_s_mult hc_s_mult hsh1 hsh2
      have hsqV : Real.sqrt (∑ k : J_s, (w_s k) ^ 2) ≤ Real.sqrt v :=
        Real.sqrt_le_sqrt hw_s_sumV
      calc opNorm (D_ns * η_s - η_s * D_ns)
          ≤ C_81_right * Real.sqrt (∑ k : J_s, (w_s k) ^ 2) *
              Real.sqrt (∑ k : J_s, (w_s k) ^ 2) := h81
        _ ≤ C_81_right * Real.sqrt v * Real.sqrt v :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqV hC81_right_pos.le) hsqV
              (Real.sqrt_nonneg _) (by positivity)
        _ = C_81_right * v := by rw [mul_assoc, Real.mul_self_sqrt hv_nn]
    let η_τ := NormedSpace.exp (((τ : ℝ) : ℂ) • D_mat) * (B_op - D_star) *
      NormedSpace.exp (((-τ : ℝ) : ℂ) • D_mat)
    have hherm0 : hermPart (B_op - D_star) = 0 := hermPart_sub_hermPart B_op
    have hherm_eq : hermPart η_τ = hermPart (η_τ - (B_op - D_star)) := by
      rw [hermPart_sub, hherm0, sub_zero]
    change opNorm (hermPart η_τ) ≤ _
    rw [hherm_eq]
    refine ((opNorm_hermPart_le _).trans hmvt).trans ?_
    have h1 : C_81_right ≤ C_σ := by
      have : C_81_right ≤ max C_81_right C_tail := le_max_left _ _
      dsimp only [C_σ]; linarith
    have h2 : C_81_right ≤ 2 * C_σ := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hv_nn) (abs_nonneg τ)
  -- Step C.4: Assemble `D_star` and prove both assertions!
  refine ⟨D_star, isHermitian_hermPart B_op, ?_, ?_⟩
  · -- First assertion: `D_star` moment bound!
    intro t s ht0 ht1 hs
    have hZt : 0 < tiltedZ (F * (Ω * Ωᴴ) * Fᴴ) A.toMatrix t := by
      rw [← hρ₀_eq]
      exact @tiltedZ_pos _ _ _ hne_cfg _ _ _ hH hA_herm hF_unit t
    have hmin_nn : 0 ≤ min u (Real.sqrt (v * w)) :=
      le_min (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.sqrt_nonneg _)
    have hode := @hsNorm_mul_tiltedPsi_ode_bound _ _ _ hne_cfg
      A.toMatrix A_star F Ω L D_star t
      hA_herm hZt hF_unit hΩ_unit (commute_choice_toMatrix A choice)
      (α₁ := C_total * σ * (v + min u (Real.sqrt (v * w))))
      (α₂ := 0)
      (β₂ := C_σ * v)
      (by positivity) le_rfl (by positivity)
      (fun τ hτ => hleft_drift t τ ht0 ht1 hτ)
      (fun τ hτ => by
        rw [zero_add, ← mul_assoc]
        exact hright_core D_star hD_star_sh τ hτ)
      s hs
    rw [← hρ₀_eq, add_zero] at hode
    exact hode
  · -- Second assertion: `choice = Sum.inr i` localized `D_loc = condExp (geom.Uplus i) D_star`!
    intro i hchoice
    let D_loc := condExp (geom.Uplus i) D_star
    have hD_loc_herm : D_loc.IsHermitian :=
      condExp_isHermitian (geom.Uplus i) (isHermitian_hermPart B_op)
    have hD_loc_supp : SupportedOn (geom.Uplus i) D_loc :=
      supportedOn_condExp (geom.Uplus i) D_star
    have hD_loc_ns : D_loc - ((a_star : ℝ) : ℂ) • 1 =
        condExp (geom.Uplus i) (D_star - ((a_star : ℝ) : ℂ) • 1) := by
      dsimp only [D_loc]
      rw [condExp_sub, condExp_smul,
        condExp_eq_self_of_supportedOn hd0 (SupportedOn.one (geom.Uplus i))]
    have hD_loc_sh : HasAllShellWeights c_s w_s prof_B (D_loc - ((a_star : ℝ) : ℂ) • 1) := by
      rw [hD_loc_ns]
      exact fun lam hlam => SupportedOn.condExp_hasShellWeights hd0 (geom.Uplus i)
        (hD_star_sh lam hlam)
    rcases hA_star_arm i hchoice with ⟨hc_s_Ki, hc_s_mult_L⟩
    have htail_bd : ∀ τ : ℝ, |τ| ≤ 1 →
        opNorm (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) * (D_star - D_loc) *
          NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc)) ≤
          C_tail * Real.exp (-geom.g) :=
      fun τ hτ => lem_8_2_Dloc_tail hd0 hp hcstar hCgeom hJA geom hgeom i a_star c_s w_s
        hc_s_K hc_s_lev hw_s_bd hc_s_Ki hc_s_mult_L
        (fun j => (hw_s_bd j).2.trans (max_le (by linarith) (by linarith)))
        hprof_B_pos hCballD_pos (fun M hM => (hconj_D geom c_s w_s 0 M hM).1)
        D_star hD_star_sh τ hτ
    -- Apply `hsNorm_mul_tiltedPsi_ode_bound` to `D_loc`!
    refine ⟨D_loc, hD_loc_herm, hD_loc_supp, ?_⟩
    intro t s ht0 ht1 hs
    have hA_star_eq : A_star = (A.arm i).toMatrix := by
      dsimp only [A_star]; rw [hchoice]
    rw [← hA_star_eq]
    have hZt : 0 < tiltedZ (F * (Ω * Ωᴴ) * Fᴴ) A.toMatrix t := by
      rw [← hρ₀_eq]
      exact @tiltedZ_pos _ _ _ hne_cfg _ _ _ hH hA_herm hF_unit t
    have hmin_nn : 0 ≤ min u (Real.sqrt (v * w)) :=
      le_min (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.sqrt_nonneg _)
    have hode := @hsNorm_mul_tiltedPsi_ode_bound _ _ _ hne_cfg
      A.toMatrix A_star F Ω L D_loc t
      hA_herm hZt hF_unit hΩ_unit (commute_choice_toMatrix A choice)
      (α₁ := C_total * σ * (v + min u (Real.sqrt (v * w))))
      (α₂ := C_σ * Real.exp (-geom.g))
      (β₂ := C_σ * v)
      (by positivity) (by positivity) (by positivity)
      (fun τ hτ => hleft_drift t τ ht0 ht1 hτ)
      (fun τ hτ => by
        have hsplit : NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) *
              (B_op - D_loc) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc) =
            NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) *
              (B_op - D_star) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc) +
            NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) *
              (D_star - D_loc) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc) := by
          have : B_op - D_loc = (B_op - D_star) + (D_star - D_loc) := by abel
          rw [this, Matrix.mul_add, Matrix.add_mul]
        change opNorm (hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) *
          (B_op - D_loc) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc))) ≤ _
        rw [hsplit, hermPart_add]
        have h1 := hright_core D_loc hD_loc_sh τ hτ
        have h2 := (opNorm_hermPart_le _).trans (htail_bd τ hτ)
        have hCtail_le : C_tail ≤ C_σ := by
          have : C_tail ≤ max C_81_right C_tail := le_max_right _ _
          dsimp only [C_σ]; linarith
        have h2' : C_tail * Real.exp (-geom.g) ≤ C_σ * Real.exp (-geom.g) :=
          mul_le_mul_of_nonneg_right hCtail_le (Real.exp_nonneg _)
        unfold opNorm at h1 h2 ⊢
        calc ‖hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) *
                (B_op - D_star) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc)) +
              hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) *
                (D_star - D_loc) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc))‖
            ≤ ‖hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) *
                (B_op - D_star) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc))‖ +
              ‖hermPart (NormedSpace.exp (((τ : ℝ) : ℂ) • D_loc) *
                (D_star - D_loc) * NormedSpace.exp (((-τ : ℝ) : ℂ) • D_loc))‖ :=
              norm_add_le _ _
          _ ≤ 2 * C_σ * v * |τ| + C_σ * Real.exp (-geom.g) := by linarith
          _ = C_σ * Real.exp (-geom.g) + 2 * (C_σ * v) * |τ| := by ring)
      s hs
    rw [← hρ₀_eq] at hode
    refine hode.trans (le_of_eq ?_)
    congr 1; ring

end Lemma82


end ThermalTriviality
