/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FinalSums

/-!
# The two bounds `Q_E` and `Q_m` of the November eigenpair and their comparison

## Motivation

`EigenResidual.Assembly` bounds the energy of the residual of the stored eigenpair by `4π 22³ Q_E`
and its mass from below by `4π 22³ Q_m`, for every `Q_E` above a sum of upper products over the 8032
nodes and every `Q_m` below a sum of lower products. Which numbers are `Q_E` and `Q_m` for the
stored row sums and the stored weights, and is `Q_E ≤ ε_v² Q_m`?

## The idea

`EigenResidual.FinalSums` has the first and the second entries of the 8032 products of each sum as
natural numbers that the kernel added. Their differences over the denominators of the weights and of
the row ends are `Q_E = 1.547633·10⁻¹⁶` and `Q_m = 7.473465·10⁻⁶`, and the two sums of
`EigenResidual.Assembly` are bounded by them because each real term is bounded by its pair. One
inequality of natural numbers compares them: `Q_E ≤ (481/10⁸)² Q_m` holds with a margin of 10.49
percent.

## Main results

All for one example, the stored numbers of the November eigenpair.

* `eigenEnergyBound`, `eigenMassBound`: the numbers `Q_E` and `Q_m`.
* `eigenEnergySum_le`, `le_eigenMassSum`: the hypotheses `hQ` of the two theorems of
  `EigenResidual.Assembly`.
* `eigenBounds_compare`: `0 < Q_m` and `Q_E ≤ (481/10⁸)² Q_m`.

## Relations

The sums are `sum_upperProd_le_of_pairs` and `le_sum_lowerProd_of_pairs`, the comparison
`bounds_compare` (`EigenResidual.FinalSumPairs`), with the four sums and the row ends of
`EigenResidual.FinalSums`. `integral_inner_rawResidual_le_of_rowChecks` and
`le_integral_inner_cartesianVelocity_of_rowChecks` take the two sums, and
`November.rawResidualBound_of_integrals` the comparison.

## What stays open

Nothing is proved here about the eigenpair: the row checks, the checks of the weights and the errors
of the node variables are in other modules, and `EigenResidual.Final` puts them together.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics Finset

/-! ### The two bounds -/

/-- **The bound `Q_E` of the node sum of the energy of the residual**:
`(eigenEnergyPosTotal - eigenEnergyNegTotal)` over the denominators of the weights and of the row
ends, about `1.547632820·10⁻¹⁶`. -/
noncomputable def eigenEnergyBound : ℝ :=
  ((eigenEnergyPosTotal : ℝ) - eigenEnergyNegTotal) /
    (eigenWeightDen * ((eigenRowDen : ℝ) * eigenEnergyUnit))

/-- **The bound `Q_m` of the node sum of the mass**: `(eigenMassPosTotal - eigenMassNegTotal)` over
the denominators of the weights and of the row ends, about `7.473464742·10⁻⁶`. -/
noncomputable def eigenMassBound : ℝ :=
  ((eigenMassPosTotal : ℝ) - eigenMassNegTotal) /
    (eigenWeightDen * ((eigenRowDen : ℝ) * eigenMassUnit))

-- The unit of the row sums has powers of two with exponents above 256, the default limit up to
-- which a power of natural numbers is evaluated during elaboration. All of them are below 2000.
set_option exponentiation.threshold 2000 in
/-- **The sum of the upper products of the energy is at most `Q_E`**, in the form of the hypothesis
`hQ` of `integral_inner_rawResidual_le_of_rowChecks` with `NB = 2008`, `P = 1410`,
`stored = eigenStored`, `tol = eigenTol`, `ρ = 1 / 2 ^ 47`, `κ = eigenKappa`, `δ = 2 / 10 ^ 15`,
`whi = eigenWeightUpper` and `Q = eigenEnergyBound`. No row check and no weight check is used: the
statement is about the stored numbers. -/
theorem eigenEnergySum_le :
    ∑ i ∈ range (2 * (2 * 2008)), upperProd (eigenWeightUpper i)
        (((1 - 1 / 2 ^ 47) *
              (((eigenStored (nodeRow 2008 i) (nodePattern 2008 i) : ℝ) -
                eigenTol (nodeRow 2008 i) (nodePattern 2008 i)) /
              ((1410 : ℕ) * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2)) -
            (1 + 1 / eigenKappa (nodePattern 2008 i)) * (3 * (2 / 10 ^ 15) ^ 2)) /
          (1 + eigenKappa (nodePattern 2008 i)))
        ((1 + eigenKappa (nodePattern 2008 i)) *
            (((eigenStored (nodeRow 2008 i) (nodePattern 2008 i) : ℝ) +
              eigenTol (nodeRow 2008 i) (nodePattern 2008 i)) /
              ((1410 : ℕ) * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2)) +
          (1 + 1 / eigenKappa (nodePattern 2008 i)) * (3 * (2 / 10 ^ 15) ^ 2)) ≤
      eigenEnergyBound := by
  rw [eigenEnergyUnit_cast]
  exact sum_upperProd_le_of_pairs (w := eigenWeightUpperIntPair) (loP := eigenEnergyLo)
    (hiP := eigenEnergyHi) eigenWeightDen_pos eigenEnergyDen_pos (fun _ _ ↦ rfl)
    (fun i _ ↦ eigenLoPair_le eigenEnergyUnit_pos (by norm_num) eigenDelta_eq
      (nodePattern_lt 2008 i))
    (fun i _ ↦ eigenHiPair_le eigenEnergyUnit_pos (by norm_num) eigenDelta_eq
      (nodePattern_lt 2008 i))
    eigenEnergyPos_sum eigenEnergyNeg_sum

-- The unit of the row sums has powers of two with exponents above 256, the default limit up to
-- which a power of natural numbers is evaluated during elaboration. All of them are below 2000.
set_option exponentiation.threshold 2000 in
/-- **The sum of the lower products of the mass is at least `Q_m`**, in the form of the hypothesis
`hQ` of `le_integral_inner_cartesianVelocity_of_rowChecks` with `NB = 2008`, `P = 1410`,
`stored = eigenStored`, `tol = eigenTol`, `ρ = 1 / 2 ^ 47`, `κ = eigenKappa`, `δ = 1 / 10 ^ 13`,
`wlo = eigenWeightLower` and `Q = eigenMassBound`. No row check and no weight check is used: the
statement is about the stored numbers. -/
theorem le_eigenMassSum :
    eigenMassBound ≤ ∑ i ∈ range (2 * (2 * 2008)), lowerProd (eigenWeightLower i)
        (((1 - 1 / 2 ^ 47) *
              (((eigenStored (nodeRow 2008 i) (4 + massIndex (nodePattern 2008 i)) : ℝ) -
                eigenTol (nodeRow 2008 i) (4 + massIndex (nodePattern 2008 i))) /
              ((1410 : ℕ) * 2 ^ 100 * (2 ^ 306) ^ 2)) -
            (1 + 1 / eigenKappa (nodePattern 2008 i)) * (3 * (1 / 10 ^ 13) ^ 2)) /
          (1 + eigenKappa (nodePattern 2008 i)))
        ((1 + eigenKappa (nodePattern 2008 i)) *
            (((eigenStored (nodeRow 2008 i) (4 + massIndex (nodePattern 2008 i)) : ℝ) +
              eigenTol (nodeRow 2008 i) (4 + massIndex (nodePattern 2008 i))) /
              ((1410 : ℕ) * 2 ^ 100 * (2 ^ 306) ^ 2)) +
          (1 + 1 / eigenKappa (nodePattern 2008 i)) * (3 * (1 / 10 ^ 13) ^ 2)) := by
  rw [eigenMassUnit_cast]
  exact le_sum_lowerProd_of_pairs (w := eigenWeightLowerIntPair) (loP := eigenMassLo)
    (hiP := eigenMassHi) eigenWeightDen_pos eigenMassDen_pos (fun _ _ ↦ rfl)
    (fun i _ ↦ eigenLoPair_le eigenMassUnit_pos (by norm_num) eigenMassDelta_eq
      (nodePattern_lt 2008 i))
    (fun i _ ↦ eigenHiPair_le eigenMassUnit_pos (by norm_num) eigenMassDelta_eq
      (nodePattern_lt 2008 i))
    eigenMassPos_sum eigenMassNeg_sum

/-! ### The comparison -/

/-- The unit of the sums of the residual is `968² · 2^846` times the unit of the sums of the mass
(kernel). -/
theorem eigenUnit_ratio : eigenEnergyUnit = 968 ^ 2 * 2 ^ 846 * eigenMassUnit := by
  cega

/-- The numerator of the bound of the mass is positive (kernel). -/
theorem eigenMassTotal_lt : eigenMassNegTotal < eigenMassPosTotal := by
  cega

/-- **The comparison in natural numbers** (kernel): with `ε_v² = 231361 / 10^16` and the ratio
`968² · 2^846` of the units, the numerator of the bound of the energy times `10^16` is at most
`231361 · 968² · 2^846` times the numerator of the bound of the mass. The subtractions are moved to
the other side. -/
theorem eigenBounds_check :
    eigenEnergyPosTotal * 10 ^ 16 + 231361 * (968 ^ 2 * 2 ^ 846) * eigenMassNegTotal ≤
      231361 * (968 ^ 2 * 2 ^ 846) * eigenMassPosTotal + eigenEnergyNegTotal * 10 ^ 16 := by
  cega

-- The unit of the row sums has powers of two with exponents above 256, the default limit up to
-- which a power of natural numbers is evaluated during elaboration. All of them are below 2000.
set_option exponentiation.threshold 2000 in
/-- **The comparison of the two bounds**: `0 < Q_m` and `Q_E ≤ ε_v² Q_m` with `ε_v = 481 / 10^8`.
The margin is 10.49 percent of `ε_v² Q_m`. -/
theorem eigenBounds_compare :
    0 < eigenMassBound ∧ eigenEnergyBound ≤ (481 / 10 ^ 8) ^ 2 * eigenMassBound := by
  have hε : ((481 : ℝ) / 10 ^ 8) ^ 2 =
      ((231361 : ℕ) : ℝ) / ((10 ^ 16 : ℕ) : ℝ) := by
    norm_num
  rw [hε]
  exact bounds_compare eigenWeightDen_pos eigenRowDen_pos eigenMassUnit_pos (by positivity)
    (by positivity) eigenUnit_ratio eigenMassTotal_lt eigenBounds_check

end NavierStokes.Nonuniqueness.Exact.EigenResidual
