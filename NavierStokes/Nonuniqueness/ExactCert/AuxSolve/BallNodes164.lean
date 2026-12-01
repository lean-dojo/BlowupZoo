/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes152

/-!
# The nodes 0 to 7 of the panel 41 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `41`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `152` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 41 + i`, `0 ≤ i ≤ 7` (one example each): the literals
`solveBallTab{n}` and `solveBallNodeOut{n}` with the checks `solveBallRowsCheck_node{n}` and
`solveBallOutputCheck_node{n}`.

## Relations

`solveBallGroup`, `solveBallRowsCheck`, `solveBallBlock`, `solveBallOutputCheck` are of
`BallNodeCheck.lean`, the programs behind them of `BallBlockPrograms.lean`, and `kernel_nat%`
of `Upstream/SymLean/Numerics/KernelLiteral.lean`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-solve-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `0` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1312 : ℕ := kernel_nat% (solveBallGroup 41 0)

/-- At the node `0` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1312 : solveBallRowsCheck 41 0 solveBallTab1312 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1312 : ℕ :=
  kernel_nat% (solveBallBlock 41 0 solveBallTab1312)

/-- At the node `0` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1312 :
    solveBallOutputCheck 41 0 solveBallTab1312 solveBallNodeOut1312 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1313 : ℕ := kernel_nat% (solveBallGroup 41 1)

/-- At the node `1` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1313 : solveBallRowsCheck 41 1 solveBallTab1313 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1313 : ℕ :=
  kernel_nat% (solveBallBlock 41 1 solveBallTab1313)

/-- At the node `1` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1313 :
    solveBallOutputCheck 41 1 solveBallTab1313 solveBallNodeOut1313 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1314 : ℕ := kernel_nat% (solveBallGroup 41 2)

/-- At the node `2` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1314 : solveBallRowsCheck 41 2 solveBallTab1314 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1314 : ℕ :=
  kernel_nat% (solveBallBlock 41 2 solveBallTab1314)

/-- At the node `2` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1314 :
    solveBallOutputCheck 41 2 solveBallTab1314 solveBallNodeOut1314 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1315 : ℕ := kernel_nat% (solveBallGroup 41 3)

/-- At the node `3` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1315 : solveBallRowsCheck 41 3 solveBallTab1315 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1315 : ℕ :=
  kernel_nat% (solveBallBlock 41 3 solveBallTab1315)

/-- At the node `3` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1315 :
    solveBallOutputCheck 41 3 solveBallTab1315 solveBallNodeOut1315 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1316 : ℕ := kernel_nat% (solveBallGroup 41 4)

/-- At the node `4` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1316 : solveBallRowsCheck 41 4 solveBallTab1316 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1316 : ℕ :=
  kernel_nat% (solveBallBlock 41 4 solveBallTab1316)

/-- At the node `4` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1316 :
    solveBallOutputCheck 41 4 solveBallTab1316 solveBallNodeOut1316 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1317 : ℕ := kernel_nat% (solveBallGroup 41 5)

/-- At the node `5` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1317 : solveBallRowsCheck 41 5 solveBallTab1317 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1317 : ℕ :=
  kernel_nat% (solveBallBlock 41 5 solveBallTab1317)

/-- At the node `5` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1317 :
    solveBallOutputCheck 41 5 solveBallTab1317 solveBallNodeOut1317 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1318 : ℕ := kernel_nat% (solveBallGroup 41 6)

/-- At the node `6` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1318 : solveBallRowsCheck 41 6 solveBallTab1318 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1318 : ℕ :=
  kernel_nat% (solveBallBlock 41 6 solveBallTab1318)

/-- At the node `6` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1318 :
    solveBallOutputCheck 41 6 solveBallTab1318 solveBallNodeOut1318 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1319 : ℕ := kernel_nat% (solveBallGroup 41 7)

/-- At the node `7` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1319 : solveBallRowsCheck 41 7 solveBallTab1319 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1319 : ℕ :=
  kernel_nat% (solveBallBlock 41 7 solveBallTab1319)

/-- At the node `7` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1319 :
    solveBallOutputCheck 41 7 solveBallTab1319 solveBallNodeOut1319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
