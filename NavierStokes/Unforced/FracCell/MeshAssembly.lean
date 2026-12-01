/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StMesh

/-!
# The flux and stream statement from its three parts

## Motivation

Cells of a mesh share data on common faces. For the axisymmetric mode the flux through a face
segment is tied to the values of a stream function at the ends of the segment. This module
puts the three statements on fluxes and stream values into the one statement that the mesh
argument uses. It serves the analogue with fractional dissipation (question `unforced`), in the
cell calculus.

## The idea

`streamValue L x r z o` is the moment of `ρ` times the axisymmetric mode of the axial velocity
over the segment `[0, r]` at the height `z`: the flux through the disc of radius `r`, which is
the value of the stream function at `(r, z)`. `FluxStreamStatement` has three clauses: the flux
of the radial velocity through a radial segment is the difference of the stream values at its
ends; the same for the axial velocity through a height segment; and the stream value vanishes
on the plane `z = 0`. Each clause is one of the three hypotheses, so the proof is a
conjunction.

## Main results

* **all** `Breakdown.CellCert.CellCoordinates.fluxStream_of`: `FluxRadialStatement`,
  `FluxHeightStatement` and `StreamPlaneStatement` together give `FluxStreamStatement`, for
  every admissible field, every layout of the same order and every face segment.

## Relations

The three hypotheses are defined in `NavierStokes.Unforced.FracCell.StMesh`, and
`Breakdown.CellCert.CellCoordinates.FluxStreamStatement` and
`Breakdown.CellCert.CellCoordinates.streamValue` in `NavierStokes.Unforced.FracCell.MeshDefs`.
The hypotheses are proved in `NavierStokes.Unforced.FracCell.MeshFluxRadial`,
`NavierStokes.Unforced.FracCell.MeshFluxHeight` and
`NavierStokes.Unforced.FracCell.MeshStreamPlane`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses the theorem.

## What stays open

The three parts are hypotheses of this module; other modules prove them.
-/

@[expose] public section

noncomputable section

namespace Breakdown.CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

theorem fluxStream_of (h1 : FluxRadialStatement) (h2 : FluxHeightStatement) (h3 : StreamPlaneStatement) :
    FluxStreamStatement := by
  intro k N c x hx L hL S hS o o'
  exact ⟨fun h1' h2' h3' h4' h5' => h1 c x hx L hL S hS o o' h1' h2' h3' h4' h5',
    fun h1' h2' h3' h4' => h2 c x hx L hL S hS o o' h1' h2' h3' h4',
    fun r o hr ho => h3 c x hx L hL r o hr ho⟩

end CellCoordinates

end Breakdown.CellCert
