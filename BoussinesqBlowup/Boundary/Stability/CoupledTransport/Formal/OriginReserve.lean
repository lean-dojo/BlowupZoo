module

public import BoussinesqBlowup.Boundary.Interfaces.StrainBudget

/-!
# Paying a frozen strain correction from the uncut origin term

## Motivation
When can the point price pay for a repair without spending any strict damping margin?

## The idea
Keep the same nonnegative error in both origin estimates. The excess multiplier can pay
an integral measured in the normalized forcing units. Restore the energy only at the end.

## Main results
* `FrozenProfile.uncutEta_origin_with_repair` (family): the repaired physical mass and the
  exact point term fit within the old additive point price.

## Relations
Uses `FrozenProfile.poissonStrain` and the origin summand of `StrainBounds.joint_le`.
`lintegral_full_strain_le_rectangle` is one source of a debit before quadrant normalization.

## What stays open
The archive must actually pay the stated origin price with the rest of the eta row intact,
and the normalized repair has to fit. A positive old damping gap alone proves neither.
-/

public noncomputable section

open scoped ENNReal

namespace Boussinesq.BoundaryBlowup.FrozenProfile

/-- If the excess origin multiplier pays the normalized increase, the physical increase
and the point term of the uncut eta row fit the existing point allowance. The rest of the
forcing can retain its old price. -/
theorem uncutEta_origin_with_repair (P : FrozenProfile) {factor velocity allowance : ℝ}
    {repair : ℝ≥0∞} (hfactor : (strainEnergyScale 2 : ℝ) ≤ factor)
    (hvelocity : (scalarScale 2 : ℝ) * energyThreshold + |P.poissonStrain| ≤
      velocity * energyThreshold)
    (hallow : factor * (velocity * energyThreshold) ≤ allowance)
    (hrepair : repair ≤ ENNReal.ofReal ((factor - strainEnergyScale 2) *
      ((scalarScale 2 : ℝ) * energyThreshold))) :
    ENNReal.ofReal (energyThreshold : ℝ) * repair + ENNReal.ofReal ((strainEnergyScale 2 : ℝ) *
      ((scalarScale 2 : ℝ) * energyThreshold + |P.poissonStrain|) * energyThreshold) ≤
      ENNReal.ofReal (allowance * energyThreshold) := by
  have hgamma : 0 ≤ (strainEnergyScale 2 : ℝ) := by norm_num [strainEnergyScale, scalarScale]
  have hbase : 0 ≤ (scalarScale 2 : ℝ) * energyThreshold := by
    norm_num [scalarScale, energyThreshold]
  have henergy : 0 ≤ (energyThreshold : ℝ) := energyThreshold_pos.le
  have hcost := mul_nonneg (sub_nonneg.mpr hfactor) hbase
  have hpoint := mul_nonneg hgamma (add_nonneg hbase (abs_nonneg P.poissonStrain))
  have hmass := mul_le_mul_right hrepair (ENNReal.ofReal (energyThreshold : ℝ))
  apply (add_le_add hmass le_rfl).trans
  rw [← ENNReal.ofReal_mul henergy, ← ENNReal.ofReal_add (mul_nonneg henergy hcost)
    (mul_nonneg hpoint henergy)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (energyThreshold : ℝ), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ henergy
  nlinarith only [hallow, mul_le_mul_of_nonneg_left hvelocity (hgamma.trans hfactor),
    mul_nonneg (sub_nonneg.mpr hfactor) (abs_nonneg P.poissonStrain)]

end Boussinesq.BoundaryBlowup.FrozenProfile
