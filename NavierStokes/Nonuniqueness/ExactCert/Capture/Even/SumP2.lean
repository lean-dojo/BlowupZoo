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
# Columns `12` to `17` of the residual test of the even sector

## Motivation

Are the stored sums of the columns `12` to `17` of the residual test the sums of the squares of
the entry bounds over the `1257` modes?

## The idea

The kernel computes each column again: for every mode the residual at the centre, the width of the
energy and the envelope, squared and weighted by an integer above the reciprocal of the lower
energy.

## Main results

* `evenSumP_check_12` to `evenSumP_check_17` (one example).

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

/-- The sum of the column `12` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_12 : ∀ j : Fin 18, 12 ≤ j.val → j.val < 13 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `13` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_13 : ∀ j : Fin 18, 13 ≤ j.val → j.val < 14 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `14` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_14 : ∀ j : Fin 18, 14 ≤ j.val → j.val < 15 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `15` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_15 : ∀ j : Fin 18, 15 ≤ j.val → j.val < 16 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `16` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_16 : ∀ j : Fin 18, 16 ≤ j.val → j.val < 17 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

/-- The sum of the column `17` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem evenSumP_check_17 : ∀ j : Fin 18, 17 ≤ j.val → j.val < 18 →
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  cega [fast, batch := 18]

end NavierStokes.Nonuniqueness.Exact.November
