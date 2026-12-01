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
# Columns `17` to `24` of the residual test of the odd sector

## Motivation

Are the stored sums of the columns `17` to `24` of the residual test the sums of the squares of
the entry bounds over the `1260` modes?

## The idea

The kernel computes each column again: for every mode the residual at the centre, the width of the
energy and the envelope, squared and weighted by an integer above the reciprocal of the lower
energy.

## Main results

* `oddSumP_check_17` to `oddSumP_check_24` (one example).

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

/-- The sum of the column `17` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_17 : ∀ j : Fin 25, 17 ≤ j.val → j.val < 18 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `18` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_18 : ∀ j : Fin 25, 18 ≤ j.val → j.val < 19 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `19` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_19 : ∀ j : Fin 25, 19 ≤ j.val → j.val < 20 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `20` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_20 : ∀ j : Fin 25, 20 ≤ j.val → j.val < 21 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `21` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_21 : ∀ j : Fin 25, 21 ≤ j.val → j.val < 22 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `22` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_22 : ∀ j : Fin 25, 22 ≤ j.val → j.val < 23 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `23` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_23 : ∀ j : Fin 25, 23 ≤ j.val → j.val < 24 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

/-- The sum of the column `24` of the residual test. One column for each theorem: the
kernel work of a column stays inside the default heartbeat limit of a declaration. -/
theorem oddSumP_check_24 : ∀ j : Fin 25, 24 ≤ j.val → j.val < 25 →
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Exact.November
