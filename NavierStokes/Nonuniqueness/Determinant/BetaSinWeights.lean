/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightUpperPart2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.BetaSinWeightLowerPart2

/-!
# The stored two-sided sine-weight bounds at the `β` nodes

The three checked ranges of each side cover every node, so each stored bound equals its
definition from the stored cosines and every stored lower bound is positive
(`betaWeightUpper_check`, `betaWeightLower_check`). Every sine-rule weight with `1806` intervals
lies between its two stored bounds over `1806 · 2 ^ 100` (`betaWeightLower_le_quarterSinWeight`,
`quarterSinWeight_le_betaWeightUpper`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics CAS.Analysis

/-- At each of the 1,807 β-nodes, the stored upper sine-rule numerator is exactly the construction
from the stored cosine words, with 1,806 intervals and 100-bit precision. -/
theorem betaWeightUpper_check (n : Fin 1807) :
    betaWeightUpper n = sinWeightUpper 1806 100 betaCosWord n := by
  have h01 := rangeAll_append betaWeightUpper_range0 betaWeightUpper_range1
  have h := rangeAll_append h01 betaWeightUpper_range2
  exact forall_of_rangeAll h n

/-- At each β-node, the stored lower sine-rule numerator equals its 100-bit construction and is
strictly positive, including both endpoint nodes. -/
theorem betaWeightLower_check (n : Fin 1807) :
    betaWeightLower n = sinWeightLower 1806 100 betaCosWord n ∧ 0 < betaWeightLower n := by
  have h01 := rangeAll_append betaWeightLower_range0 betaWeightLower_range1
  have h := rangeAll_append h01 betaWeightLower_range2
  exact forall_of_rangeAll h n

/-- Every sine-rule weight with `1806` intervals is at least its stored lower bound. -/
theorem betaWeightLower_le_quarterSinWeight (n : Fin 1807) :
    (betaWeightLower n : ℝ) / (1806 * 2 ^ 100) ≤ quarterSinWeight 1806 n := by
  obtain ⟨h, hpos⟩ := betaWeightLower_check n
  rw [h] at hpos ⊢
  exact le_quarterSinWeight_of_sinWeightLower_betaCosWord n hpos

/-- Every sine-rule weight with `1806` intervals is at most its stored upper bound. -/
theorem quarterSinWeight_le_betaWeightUpper (n : Fin 1807) :
    quarterSinWeight 1806 n ≤ (betaWeightUpper n : ℝ) / (1806 * 2 ^ 100) := by
  rw [betaWeightUpper_check]
  exact quarterSinWeight_le_sinWeightUpper_betaCosWord n

end NavierStokes.Nonuniqueness.Determinant
