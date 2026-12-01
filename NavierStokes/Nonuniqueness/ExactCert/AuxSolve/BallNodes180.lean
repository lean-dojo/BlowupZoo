/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes168

/-!
# The nodes 0 to 7 of the panel 45 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `45`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `168` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 45 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1440 : ℕ := kernel_nat% (solveBallGroup 45 0)

/-- At the node `0` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1440 : solveBallRowsCheck 45 0 solveBallTab1440 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1440 : ℕ :=
  kernel_nat% (solveBallBlock 45 0 solveBallTab1440)

/-- At the node `0` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1440 :
    solveBallOutputCheck 45 0 solveBallTab1440 solveBallNodeOut1440 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1441 : ℕ := kernel_nat% (solveBallGroup 45 1)

/-- At the node `1` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1441 : solveBallRowsCheck 45 1 solveBallTab1441 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1441 : ℕ :=
  kernel_nat% (solveBallBlock 45 1 solveBallTab1441)

/-- At the node `1` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1441 :
    solveBallOutputCheck 45 1 solveBallTab1441 solveBallNodeOut1441 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1442 : ℕ := kernel_nat% (solveBallGroup 45 2)

/-- At the node `2` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1442 : solveBallRowsCheck 45 2 solveBallTab1442 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1442 : ℕ :=
  kernel_nat% (solveBallBlock 45 2 solveBallTab1442)

/-- At the node `2` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1442 :
    solveBallOutputCheck 45 2 solveBallTab1442 solveBallNodeOut1442 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1443 : ℕ := kernel_nat% (solveBallGroup 45 3)

/-- At the node `3` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1443 : solveBallRowsCheck 45 3 solveBallTab1443 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1443 : ℕ :=
  kernel_nat% (solveBallBlock 45 3 solveBallTab1443)

/-- At the node `3` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1443 :
    solveBallOutputCheck 45 3 solveBallTab1443 solveBallNodeOut1443 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1444 : ℕ := kernel_nat% (solveBallGroup 45 4)

/-- At the node `4` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1444 : solveBallRowsCheck 45 4 solveBallTab1444 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1444 : ℕ :=
  kernel_nat% (solveBallBlock 45 4 solveBallTab1444)

/-- At the node `4` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1444 :
    solveBallOutputCheck 45 4 solveBallTab1444 solveBallNodeOut1444 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1445 : ℕ := kernel_nat% (solveBallGroup 45 5)

/-- At the node `5` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1445 : solveBallRowsCheck 45 5 solveBallTab1445 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1445 : ℕ :=
  kernel_nat% (solveBallBlock 45 5 solveBallTab1445)

/-- At the node `5` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1445 :
    solveBallOutputCheck 45 5 solveBallTab1445 solveBallNodeOut1445 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1446 : ℕ := kernel_nat% (solveBallGroup 45 6)

/-- At the node `6` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1446 : solveBallRowsCheck 45 6 solveBallTab1446 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1446 : ℕ :=
  kernel_nat% (solveBallBlock 45 6 solveBallTab1446)

/-- At the node `6` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1446 :
    solveBallOutputCheck 45 6 solveBallTab1446 solveBallNodeOut1446 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1447 : ℕ := kernel_nat% (solveBallGroup 45 7)

/-- At the node `7` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1447 : solveBallRowsCheck 45 7 solveBallTab1447 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1447 : ℕ :=
  kernel_nat% (solveBallBlock 45 7 solveBallTab1447)

/-- At the node `7` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1447 :
    solveBallOutputCheck 45 7 solveBallTab1447 solveBallNodeOut1447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
