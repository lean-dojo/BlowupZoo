/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualCertificate
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualSandwichData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.Remainder
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualBound

/-!
# The residual bound of the lower family

The residual of the frozen fields of the lower family (shift `μ = 21 / 200`) with the
weights `4 κ_j`, from `Shifted.shiftedResidual_pairing_le_of_certificate`: the Gram enclosure of
the residuals of the stored fields less their tables `Q` (`residualCertificate_checked`,
`dataRow_table`), the weighted radii at most `resEpsA` (`res_hεA`), the remainder fields of the
tables (`integral_norm_remainderField_sq_le`), the midpoints `resA` within `2^-50` of the
weighted centers (`resA_midpointsOk`, symmetric by `resA_symm`), `εA = resEpsANum / 2^60`
(`≈ 2.153e-08`), the sandwich certificate with `g = resG / 2^40` (`res_sandwich_check`)
and `√g / ω ≤ resDelta = 27 / 2000` (`res_deltaOk`), so
**`residual_le`**. Written by `Computation/Shifted/residual-bound-modules.py`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open NavierStokes.Selfsimilar NavierStokes.Nonuniqueness.Eigenvalue CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (shiftDiagNumerator)

/-- The numerator at `2^-60` of the bound `εA` of the midpoints of the weighted residual Gram. -/
def resEpsANum : ℤ := 24816761951

/-- The numerator at `2^-40` of the constant `g` of the sandwich certificate. -/
def resG : ℤ := 48669944

/-- The residual bound `δ ≥ √g / ω`. -/
def resDelta : ℚ := 27 / 2000

/-- The midpoints `resA` of the weighted centers. -/
theorem resA_midpointsOk : midpointsOk residualCertificate resA = true := by
  cega [fast]

/-- The midpoints are symmetric. -/
theorem resA_symm : ∀ i j, resA i j = resA j i := by
  cega [fast]

/-- The sandwich certificate of the split matrix. -/
theorem res_sandwich_check :
    sandwichCheck (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ)) (splitNumerator resA resEpsANum)
      resRQ resL resD resG 30 63 40 0 = true := by
  cega [fast]

/-- The bound `√g / ω ≤ resDelta`. -/
theorem res_deltaOk : deltaOk resG resDelta = true := by
  cega [fast]

/-- **The residual of the lower family**: the residual bound of the frozen fields of the family
with the weights `4 κ_j` at the shift `21 / 200`, the hypothesis of
`exists_unstable_eigen_mem_Ioo_of_fields`. -/
theorem residual_le :
    ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (shiftedResidual family.frozenField shiftedWeight (21 / 200) p j)
            (memLp_shiftedResidual family.frozenField family.frozenField_scale_eq
              shiftedWeight (21 / 200) p j) -
            massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ (resDelta : ℝ) * ‖h‖ * ‖x‖ :=
  shiftedResidual_pairing_le_of_certificate residualCertificate residualCertificate_checked
    dataRow_table (fun a ↦ integral_norm_remainderField_sq_le a.isLt) resA_midpointsOk resA_symm
    res_hεA (by norm_num [resEpsA, resEpsANum]) res_sandwich_check res_deltaOk

end NavierStokes.Nonuniqueness.Shifted.Lower
