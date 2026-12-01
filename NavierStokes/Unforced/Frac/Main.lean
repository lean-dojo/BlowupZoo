/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.SpaceExports
public import NavierStokes.Unforced.Frac.TorusBlowupExports

/-!
# The two fractional theorems from a rotating profile: a module of imports

## Motivation

The fractional chain ends in two modules, one for `ℝ³` and one for the torus. This module
imports both, so that one import gives the two end theorems. It is the top of the analogue
with fractional dissipation from a profile (question `unforced`).

## The idea

There is no mathematical content here. Of the two end theorems, the first is
`Breakdown.fracBreakdownOnSpace`, the second is `Breakdown.fracBreakdownOnTorus`. The exponent
is restricted to `1 < α < 5/4`, and the hypothesis is a profile that is steady in a rotating
frame.

## Main results

The module has no declarations.

## Relations

The module imports `NavierStokes.Unforced.Frac.SpaceExports` and
`NavierStokes.Unforced.Frac.TorusBlowupExports`, where the two theorems are proved. Both
theorems are used by `NavierStokes.Unforced.FracCell.FinalChain`, which imports this module.

## What stays open

Both theorems are implications from `Breakdown.RotatingFractionalProfileExists`, which is not
proved here. They are stated for `1 < α < 5/4` only.
-/

@[expose] public section
