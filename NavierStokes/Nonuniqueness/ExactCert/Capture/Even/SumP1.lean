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
# Columns `6` to `11` of the residual test of the even sector

## Motivation

Are the stored sums of the columns `6` to `11` of the residual test the sums of the squares of the
entry bounds over the `1257` modes?

## The idea

The kernel computes each column again: for every mode the residual at the centre, the width of the
energy and the envelope, squared and weighted by an integer above the reciprocal of the lower
energy.

## Main results

* `evenSumP_check_06` to `evenSumP_check_11` (one example).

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

/-- The sum of the column `6` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_06 : ∀ j : Fin 18, 6 ≤ j.val → j.val < 7 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `7` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_07 : ∀ j : Fin 18, 7 ≤ j.val → j.val < 8 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `8` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_08 : ∀ j : Fin 18, 8 ≤ j.val → j.val < 9 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `9` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_09 : ∀ j : Fin 18, 9 ≤ j.val → j.val < 10 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `10` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_10 : ∀ j : Fin 18, 10 ≤ j.val → j.val < 11 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `11` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_11 : ∀ j : Fin 18, 11 ≤ j.val → j.val < 12 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
