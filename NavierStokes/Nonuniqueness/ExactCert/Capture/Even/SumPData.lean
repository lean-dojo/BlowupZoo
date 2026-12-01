/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumData
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumData
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenNodeMag
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables

/-!
# The column sums of the residual test of the even sector

## Motivation

The second sum of (4.76) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a sum over the `18`
stored even eigenvectors of a sum over the `1257` modes. Which integers are the inner sums?

## The idea

Lean computes the sum of each column when this module is elaborated, in slots of `1295` bits,
which hold every sum for which the final inequality can pass. The modules `SumP*` check the
columns in the kernel.

## Main results

* `evenSumSPLit`, `evenSumSP` (definitions; one example).

## Relations

`residueColumn` (`Capture/SumPrograms.lean`); `evenSumResEntry`, `evenSumElO` (`SumData.lean`).
The final inequality is `evenSumR_check` (`SumQ.lean`).

## What stays open

Nothing here: the sums are checked elsewhere. Written by
`Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The sums of the `18` columns of the residual test, computed during elaboration. -/
def evenSumSPLit : ℕ := computed_nat% (packSlots 1295 18 fun j ↦
  residueColumn 1257 300 evenSumResEntry evenSumElO j)

/-- The sum of the column `j` of the residual test. -/
def evenSumSP (j : ℕ) : ℕ := slot 1295 j evenSumSPLit

end NavierStokes.Nonuniqueness.Exact.November
