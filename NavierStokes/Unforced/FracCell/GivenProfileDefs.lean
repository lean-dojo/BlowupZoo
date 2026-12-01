/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# The tangent fields of the given profile

## Motivation

The estimates for the adjoint fields of the cell system use the derivative of the given
profile with respect to each parameter at the parameter zero. This module defines that
derivative. It serves the analogue with fractional dissipation (question `unforced`), and
through the modules that import it also the cell layer of the unforced equations.

## The idea

The profile data `D` define a family of fields `p ↦ D.profile p`, `p ∈ ℝᵏ`. The tangent
field of index `i` at a point `y` is the derivative of `q ↦ D.profile q y` at `q = 0` in the
direction of the `i`-th unit vector of the parameter space.

## Main results

The module has one definition and no theorem.

* **definition** `Breakdown.CellCert.GivenFields.ProfileData.tangentField`:
  `D.tangentField i y = fderiv ℝ (fun q => D.profile q y) 0 (Pi.single i 1)`.

## Relations

The module imports `NavierStokes.Unforced.FracCert.Defs`,
`NavierStokes.Unforced.FracCell.Defs` and `NavierStokes.Unforced.FracCell.StatementDefs`, which
define the chart fields and the profile data. It is imported by more than thirty modules.
The regularity of the tangent fields is
`Breakdown.FracCellInternal.profile_tangent_regular` in
`NavierStokes.Unforced.FracCell.GivenProfileBounds`; they are used in
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquareModes`.

## What stays open

Nothing: the module only defines. The definition uses `fderiv`, which is zero where the
function is not differentiable; differentiability in the parameter is proved in
`NavierStokes.Unforced.FracCell.GivenProfileBounds`.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

namespace ProfileData

variable {k : ℕ} (D : ProfileData k)

def tangentField (i : Fin k) (y : Space) : Space :=
  fderiv ℝ (fun q : Fin k → ℝ => D.profile q y) 0 (Pi.single i 1)

end ProfileData

end GivenFields

end CellCert

end Breakdown
