/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumData
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumData
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddNodeMag
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables

/-!
# The column sums of the residual test of the odd sector

## Motivation

The second sum of (4.76) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a sum over the `25`
stored odd eigenvectors of a sum over the `1260` modes. Which integers are the inner sums?

## The idea

Lean computes the sum of each column when this module is elaborated, in slots of `1297` bits,
which hold every sum for which the final inequality can pass. The modules `SumP*` check the
columns in the kernel.

## Main results

* `oddSumSPLit`, `oddSumSP` (definitions; one example).

## Relations

`residueColumn` (`Capture/SumPrograms.lean`); `oddSumResEntry`, `oddSumElO` (`SumData.lean`). The
final inequality is `oddSumR_check` (`SumQ.lean`).

## What stays open

Nothing here: the sums are checked elsewhere. Written by
`Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The sums of the `25` columns of the residual test, computed during elaboration. -/
def oddSumSPLit : ℕ := computed_nat% (packSlots 1297 25 fun j ↦
  residueColumn 1260 300 oddSumResEntry oddSumElO j)

/-- The sum of the column `j` of the residual test. -/
def oddSumSP (j : ℕ) : ℕ := slot 1297 j oddSumSPLit

end NavierStokes.Nonuniqueness.Exact.November
