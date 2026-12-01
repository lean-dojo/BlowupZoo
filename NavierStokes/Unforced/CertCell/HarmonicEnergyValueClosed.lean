/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.HarmonicEnergyValue
public import NavierStokes.Unforced.CertCell.LocalEnergyValue
public import NavierStokes.Unforced.CertCell.LocalStrainFace
public import NavierStokes.Unforced.CertCell.LocalModeDataPair
public import NavierStokes.Unforced.CertCell.LocalRadialTrace
public import NavierStokes.Unforced.CertCell.LocalHeightWeak
public import NavierStokes.Unforced.CertCell.LocalAngularFrame
public import NavierStokes.Unforced.CertCell.LocalComponentRadial
public import NavierStokes.Unforced.CertCell.LocalComponentHeight
public import NavierStokes.Unforced.CertCell.LocalComponentAngular
public import NavierStokes.Unforced.CertCell.EnergyAeCongr
public import NavierStokes.Unforced.CertCell.HarmonicProfiles

/-!
# The value of the energy form at harmonic data, from the lift of time harmonics alone

The identity for the value of the energy form at harmonic data has five hypotheses, and four of them
are proved in the modules of the local calculus. We insert those proofs:
`Breakdown.CertCell.CellCalculus.harmonicEnergyFormValue_of_lift` shows that `HarmonicLiftStatement`
alone gives `HarmonicEnergyFormValueStatement`. `NavierStokes.Unforced.CertCell.CellLayerPartProofs`
applies it to `Breakdown.CertCell.CellCalculus.harmonicLift_holds` for the bound of the energy leaf.

## Motivation

The identity for the value of the energy form at harmonic data has five hypotheses. Four of
them are statements of the local calculus on one cell, which are proved in the `Local`
modules. This module inserts those proofs, so that only the lift of time harmonics remains.
It serves the cell form assembly of the cell layer (question `unforced`).

## The idea

The module is a composition. The data of a layout represent a local field
(`localRepresents`); the data of a pair of fields give the modes of the pair, from the radial
trace, the weak height derivative and the angular frame; the value of the energy form
follows from its radial, height and angular components; and the energies do not see null
sets.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.harmonicEnergyFormValue_of_lift`: if
  `HarmonicLiftStatement` holds, then `HarmonicEnergyFormValueStatement` holds.

A second theorem states the conclusion without hypothesis; it is not listed.

## Relations

The proof is `Breakdown.CertCell.CellCalculus.harmonicEnergyFormValue_of` applied to
`Breakdown.CertCell.LocalField.localRepresents`,
`Breakdown.CertCell.LocalField.localModeDataPair_of`,
`Breakdown.CertCell.LocalField.localEnergyValue_of` and
`Breakdown.CertCell.LocalField.energyAeCongr`. `Breakdown.CertCell.cellFormAssembly_closed`
(`NavierStokes.Unforced.CertCell.CellLayerPartProofs`) uses the result with
`Breakdown.CertCell.CellCalculus.harmonicLift_holds`.

## What stays open

The lift of time harmonics is a hypothesis of the listed theorem;
`NavierStokes.Unforced.CertCell.HarmonicProfiles` proves it.
-/

@[expose] public section

namespace Breakdown.CertCell.CellCalculus

open LocalField

/-- The lift of time harmonics gives the value of the energy form at harmonic data. If
`HarmonicLiftStatement` holds, then `HarmonicEnergyFormValueStatement` holds: for a label `ι`, a
harmonic layout with the single angular mode `ι₁`, a periodic field of second order and a periodic
pressure, the energy form with weights `e`, `eω` at the harmonic data of `ι` is `e` times the strain
energy plus `eω` times the vorticity energy of `ι`. The proof is
`Breakdown.CertCell.CellCalculus.harmonicEnergyFormValue_of` applied to the lift,
`Breakdown.CertCell.LocalField.localRepresents`,
`Breakdown.CertCell.LocalField.localModeDataPair_of` (with `localRadialTrace`,
`localHeightModeWeak`, `localAngularFrame`), `Breakdown.CertCell.LocalField.localEnergyValue_of`
(with `localComponentRadial`, `localComponentHeight`, `localComponentAngular`) and
`Breakdown.CertCell.LocalField.energyAeCongr`. -/
theorem harmonicEnergyFormValue_of_lift (h : HarmonicLiftStatement) : HarmonicEnergyFormValueStatement :=
  harmonicEnergyFormValue_of h localRepresents (localModeDataPair_of localRadialTrace localHeightModeWeak localAngularFrame)
    (localEnergyValue_of localComponentRadial localComponentHeight localComponentAngular) energyAeCongr

end Breakdown.CertCell.CellCalculus
