/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumPData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumPData

/-!
# Columns `0` to `7` of the residual test of the odd sector

## Motivation

Are the stored sums of the columns `0` to `7` of the residual test the sums of the squares of the
entry bounds over the `1260` modes?

## The idea

The kernel computes each column again: for every mode the residual at the centre, the width of the
energy and the envelope, squared and weighted by an integer above the reciprocal of the lower
energy.

## Main results

* `oddSumP_check_00` to `oddSumP_check_07` (one example).

## Relations

`oddSumSP` (`SumPData.lean`), `oddSumResEntry`, `oddSumElO` (`SumData.lean`); `residueColumn`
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
theorem oddSumP_check_00 : ∀ j : Fin 25, 0 ≤ j.val → j.val < 1 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `1` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_01 : ∀ j : Fin 25, 1 ≤ j.val → j.val < 2 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `2` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_02 : ∀ j : Fin 25, 2 ≤ j.val → j.val < 3 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `3` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_03 : ∀ j : Fin 25, 3 ≤ j.val → j.val < 4 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `4` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_04 : ∀ j : Fin 25, 4 ≤ j.val → j.val < 5 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `5` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_05 : ∀ j : Fin 25, 5 ≤ j.val → j.val < 6 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `6` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_06 : ∀ j : Fin 25, 6 ≤ j.val → j.val < 7 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `7` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_07 : ∀ j : Fin 25, 7 ≤ j.val → j.val < 8 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
