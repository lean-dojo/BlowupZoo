/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.ShapeScalarStatements
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Statement: the far field conditions give the charge bounds outside the mesh

A cell system bounds the given field outside the mesh by three scalar chart bounds, while the
treatment of the exterior needs bounds by the charges of the modes. We state the link as
`Breakdown.CertCell.Assembly.ExteriorValuesChargeHolds`: given the facts on chart bounds,
`FarFieldConditions D Tb` implies `IsRegionChargeBound` for the charges `D.charges none` on the
exterior. `Breakdown.CertCell.Assembly.exteriorValuesChargeHolds` proves it, and it is the field
`exterior_values` of `Breakdown.CertCell.CellLayerParts`.

## Motivation

The treatment of the exterior of the mesh needs bounds of the given field there by the
charges of the modes. A cell system states them through three scalar chart bounds. This module
states the link as a proposition. It serves the cell layer (question `unforced`), in the
treatment of the exterior of the mesh.

## The idea

A scalar chart bound is a function on space given by chart data; it is measurable and axially
symmetric (`ScalarShape.ChartBoundFacts`). The far field conditions of the cell layer say that
three such functions bound, on the exterior of the mesh, the strain of the given field, the
mean of its vorticity gradient and the rest of its vorticity gradient, and that the charges of
the exterior are the values of these functions in the half plane. The proposition says that
then the charges bound the given field in the sense of `IsRegionChargeBound`.

## Main results

* **definition** `Breakdown.CertCell.Assembly.ExteriorValuesChargeHolds`: the proposition
  that, given `ScalarShape.ChartBoundFacts`, for all cell layer data `D` and far field value
  sets `Tb` with `FarFieldConditions D Tb`, the charges `D.charges none` satisfy
  `IsRegionChargeBound` on `D.mesh.exterior ∩ halfPlane` for the given field.

The module has only this definition.

## Relations

`Breakdown.CertCell.Assembly.FarFieldConditions` and
`Breakdown.CertCell.Assembly.IsRegionChargeBound` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, the chart bounds in
`NavierStokes.Unforced.CertCell.ShapeScalarStatements`. The proposition is proved in
`NavierStokes.Unforced.CertCell.AssemblyExteriorValueSetsProof` and is a field of the parts of
the cell layer in `NavierStokes.Unforced.CertCell.CellLayerStatements`;
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses it.

## What stays open

The module states a proposition and proves nothing. The far field conditions are a hypothesis
that a cell system supplies.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

/-- The proposition that the far field conditions give the charge bounds outside the mesh, given
`ScalarShape.ChartBoundFacts`. That is, for all cell layer data `D` and far field value sets `Tb`
with `FarFieldConditions D Tb`, the charges `D.charges none` satisfy `IsRegionChargeBound` on
`D.mesh.exterior ∩ halfPlane` for the given field of `D` and its second derivative. -/
def ExteriorValuesChargeHolds : Prop :=
  ScalarShape.ChartBoundFacts →
    ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (Tb : FarFieldValueSets), FarFieldConditions D Tb →
      IsRegionChargeBound D.azimuthOrder (D.mesh.exterior ∩ halfPlane) D.given D.givenHess (D.charges none)

end Assembly

end CertCell

end Breakdown
