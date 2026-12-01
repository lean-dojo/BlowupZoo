/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumPData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumPData

/-!
# Columns `0` to `5` of the residual test of the even sector

## Motivation

Are the stored sums of the columns `0` to `5` of the residual test the sums of the squares of the
entry bounds over the `1257` modes?

## The idea

The kernel computes each column again: for every mode the residual at the centre, the width of the
energy and the envelope, squared and weighted by an integer above the reciprocal of the lower
energy.

## Main results

* `evenSumP_check_00` to `evenSumP_check_05` (one example).

## Relations

`evenSumSP` (`SumPData.lean`), `evenSumResEntry`, `evenSumElO` (`SumData.lean`); `residueColumn`
(`Capture/SumPrograms.lean`). `Sums.lean` joins the columns.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The sum of the column `0` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_00 : ∀ j : Fin 18, 0 ≤ j.val → j.val < 1 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `1` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_01 : ∀ j : Fin 18, 1 ≤ j.val → j.val < 2 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `2` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_02 : ∀ j : Fin 18, 2 ≤ j.val → j.val < 3 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `3` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_03 : ∀ j : Fin 18, 3 ≤ j.val → j.val < 4 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `4` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_04 : ∀ j : Fin 18, 4 ≤ j.val → j.val < 5 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `5` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_05 : ∀ j : Fin 18, 5 ≤ j.val → j.val < 6 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
