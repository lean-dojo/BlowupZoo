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
# Columns `8` to `16` of the residual test of the odd sector

## Motivation

Are the stored sums of the columns `8` to `16` of the residual test the sums of the squares of the
entry bounds over the `1260` modes?

## The idea

The kernel computes each column again: for every mode the residual at the centre, the width of the
energy and the envelope, squared and weighted by an integer above the reciprocal of the lower
energy.

## Main results

* `oddSumP_check_08` to `oddSumP_check_16` (one example).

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

/-- The sum of the column `8` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_08 : ∀ j : Fin 25, 8 ≤ j.val → j.val < 9 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `9` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_09 : ∀ j : Fin 25, 9 ≤ j.val → j.val < 10 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `10` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_10 : ∀ j : Fin 25, 10 ≤ j.val → j.val < 11 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `11` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_11 : ∀ j : Fin 25, 11 ≤ j.val → j.val < 12 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `12` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_12 : ∀ j : Fin 25, 12 ≤ j.val → j.val < 13 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `13` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_13 : ∀ j : Fin 25, 13 ≤ j.val → j.val < 14 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `14` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_14 : ∀ j : Fin 25, 14 ≤ j.val → j.val < 15 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `15` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_15 : ∀ j : Fin 25, 15 ≤ j.val → j.val < 16 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `16` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_16 : ∀ j : Fin 25, 16 ≤ j.val → j.val < 17 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
