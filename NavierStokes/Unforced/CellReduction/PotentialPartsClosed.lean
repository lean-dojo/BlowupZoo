/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotTheta
public import NavierStokes.Unforced.CellReduction.PotPhi
public import NavierStokes.Unforced.CellReduction.PotScalarOff
public import NavierStokes.Unforced.CellReduction.PotScalarOrigin
public import NavierStokes.Unforced.CellReduction.PotScalarDecay
public import NavierStokes.Unforced.CellReduction.PotFlux
public import NavierStokes.Unforced.CellReduction.PotFluxDivergence
public import NavierStokes.Unforced.CellReduction.PotFluxRadial
public import NavierStokes.Unforced.CellReduction.PotFluxPolar
public import NavierStokes.Unforced.CellReduction.PotFluxDecay
public import NavierStokes.Unforced.CellReduction.PotPressure
public import NavierStokes.Unforced.CellReduction.PotPressureWeak
public import NavierStokes.Unforced.CellReduction.PotPressureDecay
public import NavierStokes.Unforced.CellReduction.PotCell
public import NavierStokes.Unforced.CellReduction.PotGenerator
public import NavierStokes.Unforced.CertCell.CellLayerClosed
public import NavierStokes.Unforced.CertCell.ShapeSupportRadius
public import NavierStokes.Unforced.CertCell.InstanceRegular

/-!
# The regularity of all potentials of the adjoint defect, without hypotheses

One statement on potentials, the structure `PotentialPieces`, is an input of the proof that a cell
system gives an extended certificate. `Breakdown.PotentialShape.potentialParts_holds` proves it by
feeding the modules on potentials into each other: its nine fields `theta`, `phi`, `flux`,
`pressure`, `cell`, `generator`, `field_smooth`, `support` and `pin_cells` hold for all valid data.
`Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition` uses it.

## Motivation

The proof that a cell system gives an extended certificate takes one statement on
potentials, the structure `PotentialPieces`, as an input. This module proves it by feeding
the modules on potentials into each other. It serves the potentials of the adjoint defect
in the cell layer, for the clause `adjoint_defect` of the extended
certificate (question `unforced`).

## The idea

The module contains no analysis. The smoothness of a scalar away from the origin and near
it gives its decay of orders two and one, and the three together give the potentials `θ`
and `φ`. The weak divergence of the radial and of the polar part gives the weak divergence
of the flux, and with the decay the flux potential. The weak gradient and the decay give
the pressure potential. The cell potential, the generators, the joint smoothness of a shape
field, its support radius and the pin fields on cells are results of their own modules.

## Main results

* **all** `Breakdown.PotentialShape.potentialParts_holds`: the structure `PotentialPieces`:
  its nine fields `theta`, `phi`, `flux`, `pressure`, `cell`, `generator`, `field_smooth`,
  `support` and `pin_cells`, each for all valid data.
* **all** `Breakdown.PotentialShape.radialFluxPartWeak_holds`,
  `Breakdown.PotentialShape.polarFluxPartWeak_holds`: the propositions `RadialFluxPartWeak` and
  `PolarFluxPartWeak`.

## Relations

The module imports the fifteen modules on potentials of this folder, from
`NavierStokes.Unforced.CellReduction.PotTheta` to
`NavierStokes.Unforced.CellReduction.PotGenerator`, and from the folder `CertCell` the
results `Breakdown.CertCell.GivenShape.fieldJointSmooth_of`,
`Breakdown.CertCell.GivenShape.compactFieldSupportRadius_holds` and
`Breakdown.CertCell.Instance.cellMatFieldRegular`.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes the result to
`Breakdown.CellLayerSystem.isExtendedCertificate_of_parts`, and
`NavierStokes.Unforced.CertTorus.CertificateCorollary` uses it too.

## What stays open

Nothing: the statement has no hypotheses. It concerns potentials given by valid series and
entries; that the potentials of a cell system are valid is one of its conditions.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect

/-- The radial part of every flux vector of a valid potential series has its pointwise divergence as
weak divergence. This is the proposition `RadialFluxPartWeak`. The proof is
`radialFluxPart_weakDivergence` applied to each key, component and time. -/
theorem radialFluxPartWeak_holds : RadialFluxPartWeak :=
  fun P F hP hF κ hκ c σ => radialFluxPart_weakDivergence P F hP hF κ hκ c σ

/-- The polar part of every flux vector of a valid potential series has its pointwise divergence as
weak divergence. This is the proposition `PolarFluxPartWeak`. The proof is
`polarFluxPart_weakDivergence` applied to each key, component and time. -/
theorem polarFluxPartWeak_holds : PolarFluxPartWeak :=
  fun P F hP hF κ hκ c σ => polarFluxPart_weakDivergence P F hP hF κ hκ c σ

/-- The potentials of the adjoint defect have the regularity and the decay that the bridge asks, for
all valid data. This is the structure `PotentialPieces`, with nine fields. The proof fills them with
the theorems of the modules on potentials, `thetaPotentialRegular_of` and `phiPotentialRegular_of`
with the two smoothness results and `scalarDecayOrder_of`, then `fluxPotentialRegular_of`,
`pressurePotentialRegular_of`, `cellPotentialRegular_holds` and `compactFieldSecondRegular_holds`,
and with three results of the folder `CertCell`. -/
theorem potentialParts_holds : PotentialPieces where
  theta := thetaPotentialRegular_of scalarSmoothAwayFromOrigin scalarSmoothNearOrigin
    (scalarDecayOrder_of scalarSmoothAwayFromOrigin scalarSmoothNearOrigin 2)
  phi := phiPotentialRegular_of scalarSmoothAwayFromOrigin scalarSmoothNearOrigin
    (scalarDecayOrder_of scalarSmoothAwayFromOrigin scalarSmoothNearOrigin 1)
  flux := fluxPotentialRegular_of
    (fun P F hP hF σ => fluxMap_weakMatrixDivergence_of radialFluxPartWeak_holds polarFluxPartWeak_holds P F hP hF σ)
    fluxMap_measurable_decay
  pressure := pressurePotentialRegular_of pressureValue_measurable_weak pressureValue_decay_bounds
  cell := cellPotentialRegular_holds
  generator := compactFieldSecondRegular_holds
  field_smooth := fieldJointSmooth_of typeOneKeySmooth_closed typeTwoKeySmooth_closed
  support := compactFieldSupportRadius_holds
  pin_cells := Instance.cellMatFieldRegular

end PotentialShape

end Breakdown
