/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.IntegralBounds
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Trace
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.IntegralBounds
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Trace

/-!
# The signed nonlocal matrix budget

`matrixTraceFourth_lt_sixteen` bounds the fourth trace of the signed interval matrix by `16`.
Both endpoint collars are included before the rows are paired and the trace is taken. `cega`
checks the finite rational calculation in the selected native or kernel certificate profile.
The continuum certificate also needs the regular cell sum to lie in its proposed enclosure; the
theorem is only the final matrix calculation.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.3, the Schatten bound (4.36) with `p = 4`, by which `tr(X⁴) < 16` gives the bound
  `C_opt < 1` of (4.34).
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration

/-- The complete signed interval matrix has fourth-trace upper endpoint below sixteen. -/
theorem matrixTraceFourth_lt_sixteen :
    (matrixTraceFourth (pairedIntegralBox regularIntegralBox)).hi < 16 := by
  cega [fast]

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration
