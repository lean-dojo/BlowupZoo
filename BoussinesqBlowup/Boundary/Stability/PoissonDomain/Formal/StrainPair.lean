module

public import BoussinesqBlowup.Boundary.Stability.NonlinearTables
public import BoussinesqBlowup.Boundary.Interfaces.Bundle

/-!
# Keeping the same finite-rank margin at two points

## Motivation
Does replacing the auxiliary strain table by the actual integral require a larger cap?

## The idea
Only one summand changes. The old table bounded that same integral; its multiplier and the
outside Hölder factor are nonnegative. All four product estimates keep exactly the same prices.

## Main results
* `Budgets.finiteRankEnvelope_le_of_strainPair` (all): the old cap suffices.

## Relations
Uses `NonlinearTableBudget.finiteRankEnvelope` and `holderFactor_nonneg`.

## What stays open
This comparison does not evaluate the authors' combined numerical margin.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- An auxiliary strain price dominating the same integral gives a sufficient upper bound for
the physical finite-rank envelope, with all other entries and the two endpoints unchanged. -/
theorem Budgets.finiteRankEnvelope_le_of_strainPair {D : FiniteRankData} (B : Budgets D)
    (P : FrozenProfile) (price : Fin 3 → ℝ^2 → ℝ^2 → ℝ) (j : Fin 3) (x z : ℝ^2)
    (positive : 0 ≤ price j x z)
    (bound : D.strainPairCost (fun m ↦ ENNReal.ofReal (B.spaceTime.coefficient m *
      energyThreshold)) j x z ≤ ENNReal.ofReal (price j x z)) :
    B.nonlinearTables.finiteRankEnvelope B.velocity B.poissonError P B.forcing
        B.finiteRankNonlinear j x z ≤
      NonlinearTableBudget.finiteRankEnvelope
        { B.nonlinearTables with strainFlowIncrement := price } B.velocity B.poissonError
        P B.forcing B.finiteRankNonlinear j x z := by
  apply mul_le_mul_of_nonneg_left _ (holderFactor_nonneg j x z)
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal positive))
    P.strainBound_nonneg

end Boussinesq.BoundaryBlowup
