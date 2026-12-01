/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyTiedParts
public import NavierStokes.Unforced.CertCell.HarmonicSideData
public import NavierStokes.Unforced.CertCell.HarmonicProfiles

/-!
# A corner of a cell layout: the opposite radius is zero or the cell is away from the axis

## Motivation

The data of a cell layout contain values at the corners of the cell: for each angular mode
the velocity at a corner, and for the mode zero a stream value. This module holds one helper
lemma on the position of a corner: the radius of the opposite corner is zero, or the cell is
away from the axis. It states no result on the corner data of a time harmonic. It belongs to
the calculus of time harmonics of the cell layer (question `unforced`).

## The idea

The box `K` of a cell has radii `0 ≤ K.r₁ < K.r₂`. A corner of a cell layout has the radius
`K.r₁` or `K.r₂`, and its radius is not zero; the opposite corner has the other radius. If
`K.r₁ = 0`, the corner has the radius `K.r₂`, so the opposite radius is `K.r₁ = 0`. Otherwise
`K.r₁ > 0`.

## Main results

No declaration is listed by name. The module has one public declaration and no private one.
It says, for a cell layout `L` of the box `K` and every corner `i` of `L`:
`(L.cornerOther i).1 = 0` or `0 < K.r₁`.

## Relations

The lemma uses only the conditions of a cell layout, which are defined in the fractional
cell folder. `NavierStokes.Unforced.CertCell.CellLayerClosed` imports this module. No module
uses the lemma.

## What stays open

Nothing: the lemma is proved for every cell layout. The module proves no statement about the
corner data of a time harmonic.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section
