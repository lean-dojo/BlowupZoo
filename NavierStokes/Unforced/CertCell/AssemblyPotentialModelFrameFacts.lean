/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsAlgebra
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsModel
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsSection
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsGiven

/-!
# The eight facts on fields in the rotating frame, collected

The model stage takes the facts on fields in the rotating frame as one hypothesis, the structure
`FrameFacts`. The one theorem, `Breakdown.CertCell.Assembly.Internal.frameFacts`, proves it by
filling each of the eight fields with a theorem from one of four modules.
`Breakdown.CertCell.Assembly.modelStageHolds` passes it to the model stage, and
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharp` uses it for the sharp stage.

## Motivation

The model stage and the sharp stage take the facts on fields in the rotating frame as one
hypothesis. This module proves that hypothesis by collecting the eight proofs. It serves the
cell layer (question `unforced`), in the potential stage of the assembly.

## The idea

There is no new argument. Each field of the structure `FrameFacts` is filled with the
theorem of the same name from one of four modules: the algebraic facts on rotations, the
frame matrix of a model field, the measurability of sections, and the expansion of the given
field.

## Main results

* **all** `Breakdown.CertCell.Assembly.Internal.frameFacts`: the proposition `FrameFacts`
  holds.

The module has only this theorem.

## Relations

The structure `Breakdown.CertCell.Assembly.Internal.FrameFacts` is defined in
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame`. The fields are
`Breakdown.CertCell.Assembly.Internal.modelFieldFrame`,
`Breakdown.CertCell.Assembly.Internal.strainFrame`,
`Breakdown.CertCell.Assembly.Internal.vorticityGradFrame`,
`Breakdown.CertCell.Assembly.Internal.rotatedBound`,
`Breakdown.CertCell.Assembly.Internal.orbitSolid`,
`Breakdown.CertCell.Assembly.Internal.gradSection`,
`Breakdown.CertCell.Assembly.Internal.secondDerivSection` and
`Breakdown.CertCell.Assembly.Internal.givenExpansion`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLink` passes the theorem to the model
stage, and `NavierStokes.Unforced.CertCell.AssemblyPotentialSharp` uses it for the sharp
stage.

## What stays open

Nothing: the eight propositions are proved without further hypotheses.
-/

@[expose] public section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

/-- The eight facts on fields in the rotating frame hold. This is the structure
`Breakdown.CertCell.Assembly.Internal.FrameFacts`, proved without further hypotheses. The proof
fills the eight fields with `Breakdown.CertCell.Assembly.Internal.modelFieldFrame`,
`Breakdown.CertCell.Assembly.Internal.strainFrame`,
`Breakdown.CertCell.Assembly.Internal.vorticityGradFrame`,
`Breakdown.CertCell.Assembly.Internal.rotatedBound`,
`Breakdown.CertCell.Assembly.Internal.orbitSolid`,
`Breakdown.CertCell.Assembly.Internal.gradSection`,
`Breakdown.CertCell.Assembly.Internal.secondDerivSection` and
`Breakdown.CertCell.Assembly.Internal.givenExpansion`. -/
theorem frameFacts : FrameFacts where
  model_field := modelFieldFrame
  strain := strainFrame
  vorticity_grad := vorticityGradFrame
  rotated_bound := rotatedBound
  orbit_solid := orbitSolid
  grad_section := gradSection
  secondDeriv_section := secondDerivSection
  given_expansion := givenExpansion

end Internal

end Assembly

end CertCell

end Breakdown
