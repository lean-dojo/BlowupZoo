/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Integral
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.TraceBudget

/-!
# The canonical profile certificate

The exact Hermite profile has positive reserve, bounded multipliers and damping,
and six normalized L² vectors. The signed continuum Gram integrals, including
both endpoint collars, have fourth trace below sixteen. These checked estimates
give the fixed certificate used by the spatial and time-vorticity energy bounds.

## Main definitions

* `profileCertificate`: the fixed coercivity certificate of the exact Hermite profile, with its
  normalization rate `-u₀(10)/10`.

## How it works

The Hilbert transform couples the perturbation to the reference. Following Chen, Hou and Huang,
the equation-level argument, `LinearStability.Nonlocal.Interaction` and
`LinearStability.Nonlocal.Coercivity`, splits the interaction into interior terms, controlled by
Hardy estimates, and six boundary modes, controlled by a signed Gram matrix; with the damping
coefficient this gives linear production at most `-3/10` times the vorticity energy. From the
profile it needs the positive reserve `R = -D - A - 0.3` of (4.33) and the bound `C_opt < 1` of
(4.34), which Chen, Hou and Huang obtain from the Schatten norm bound (4.36) with `p = 4`; for
the Gram matrix `X` this is `tr(X⁴) < 16`. The `Canonical` folder supplies these inputs for the
exact spline. `Convolution` decodes the signed polynomial products behind the source, kernel,
curvature and velocity, `Curvature` bounds the variation between certified midpoints,
`ReserveCells` proves the positive reserve on both constant-cutoff regions, the transition and
the endpoint collars, `GramIntegration` encloses and integrates the signed matrix entries over
the regular cells and endpoint pieces, and `Certificate` assembles the result. The definition
applies `GramIntegration.profileCertificateOfIntegralBoxes` to the regular cell enclosures
`GramIntegration.RegularCells.regularIntegralBox_mem` and to the trace bound
`GramIntegration.matrixTraceFourth_lt_sixteen`. The sign pairing is part of the boundary form:
entrywise absolute values would lose the cancellation the coercivity estimate uses, and values at
mesh points alone cannot bound the matrix integral.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, equations (4.31), (4.33) and (4.34), and Section 4.3, the bound (4.36)
  with `p = 4`.
-/

@[expose] public section

open DeGregorio.Profiles

namespace DeGregorio.Stability.Nonlocal.Canonical

/-- All fixed coercivity estimates for the exact Hermite profile, with its
canonical normalization rate. The numerical and continuum bounds are proved. -/
noncomputable def profileCertificate :
    TimeDerivative.Coercivity.ProfileCertificate
      (-interpolatedVelocity exactSlopes 10 / 10) :=
  GramIntegration.profileCertificateOfIntegralBoxes
    GramIntegration.RegularCells.regularIntegralBox_mem
    GramIntegration.matrixTraceFourth_lt_sixteen

end DeGregorio.Stability.Nonlocal.Canonical
