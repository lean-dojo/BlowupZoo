/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationDerivativeBounds
public import NavierStokes.Nonuniqueness.Profile.CompensationMultiplier
public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation

/-!
# Regularity of the exact published compensation candidate

The compensation is `publishedCompensation`, with the full decoded coefficient arrays from
`approx_Q.mat`. The physical spherical matrix is continuous, and the Cartesian operator is
measurable, self-adjoint, bounded, and compactly supported. Its scalar entries
give exact `L∞` multipliers for the weak similarity form. The fluid compensation inequality
(HWY (4.71)) of the frozen candidate with this compensation is `frozen_fluid_compensation`.
The exact absolute row sums of its coefficients are checked separately in
`Certificates/CompensationBounds.lean`.

## References

* T. Y. Hou, Y. Wang and C. Yang, numerical data and original computer-assisted proof,
  [HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness/tree/615ee6f3eca3abad7b5814fe9334bcd80bea0328),
  file `data/approx_Q.mat`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open SobolevSpace SobolevSpace.GraphSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators

/-- The published matrix acts as a self-adjoint operator on Cartesian velocity vectors. -/
theorem isSelfAdjoint_publishedCompensation_cartesianOperator (x : ℝ^3) :
    IsSelfAdjoint (publishedCompensation.cartesianOperator x) :=
  publishedCompensation.isSelfAdjoint_cartesianOperator x

/-- The Cartesian published compensation vanishes exactly at and beyond radius 32. -/
theorem publishedCompensation_cartesianOperator_eq_zero_of_le {x : ℝ^3} (hx : 32 ≤ ‖x‖) :
    publishedCompensation.cartesianOperator x = 0 :=
  publishedCompensation.cartesianOperator_eq_zero_of_le hx

/-- The full published operator belongs to every whole-space `Lᵖ` space, including `L∞`. -/
theorem memLp_publishedCompensation_cartesianOperator (p : ℝ≥0∞) :
    MemLp publishedCompensation.cartesianOperator p volume :=
  publishedCompensation.memLp_cartesianOperator p

end NavierStokes.SpectralProfile
