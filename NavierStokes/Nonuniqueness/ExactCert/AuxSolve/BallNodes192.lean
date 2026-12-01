/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes180

/-!
# The nodes 0 to 7 of the panel 48 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `48`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `180` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 48 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1536 : ℕ := kernel_nat% (solveBallGroup 48 0)

/-- At the node `0` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1536 : solveBallRowsCheck 48 0 solveBallTab1536 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1536 : ℕ :=
  kernel_nat% (solveBallBlock 48 0 solveBallTab1536)

/-- At the node `0` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1536 :
    solveBallOutputCheck 48 0 solveBallTab1536 solveBallNodeOut1536 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1537 : ℕ := kernel_nat% (solveBallGroup 48 1)

/-- At the node `1` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1537 : solveBallRowsCheck 48 1 solveBallTab1537 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1537 : ℕ :=
  kernel_nat% (solveBallBlock 48 1 solveBallTab1537)

/-- At the node `1` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1537 :
    solveBallOutputCheck 48 1 solveBallTab1537 solveBallNodeOut1537 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1538 : ℕ := kernel_nat% (solveBallGroup 48 2)

/-- At the node `2` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1538 : solveBallRowsCheck 48 2 solveBallTab1538 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1538 : ℕ :=
  kernel_nat% (solveBallBlock 48 2 solveBallTab1538)

/-- At the node `2` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1538 :
    solveBallOutputCheck 48 2 solveBallTab1538 solveBallNodeOut1538 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1539 : ℕ := kernel_nat% (solveBallGroup 48 3)

/-- At the node `3` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1539 : solveBallRowsCheck 48 3 solveBallTab1539 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1539 : ℕ :=
  kernel_nat% (solveBallBlock 48 3 solveBallTab1539)

/-- At the node `3` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1539 :
    solveBallOutputCheck 48 3 solveBallTab1539 solveBallNodeOut1539 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1540 : ℕ := kernel_nat% (solveBallGroup 48 4)

/-- At the node `4` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1540 : solveBallRowsCheck 48 4 solveBallTab1540 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1540 : ℕ :=
  kernel_nat% (solveBallBlock 48 4 solveBallTab1540)

/-- At the node `4` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1540 :
    solveBallOutputCheck 48 4 solveBallTab1540 solveBallNodeOut1540 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1541 : ℕ := kernel_nat% (solveBallGroup 48 5)

/-- At the node `5` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1541 : solveBallRowsCheck 48 5 solveBallTab1541 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1541 : ℕ :=
  kernel_nat% (solveBallBlock 48 5 solveBallTab1541)

/-- At the node `5` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1541 :
    solveBallOutputCheck 48 5 solveBallTab1541 solveBallNodeOut1541 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1542 : ℕ := kernel_nat% (solveBallGroup 48 6)

/-- At the node `6` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1542 : solveBallRowsCheck 48 6 solveBallTab1542 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1542 : ℕ :=
  kernel_nat% (solveBallBlock 48 6 solveBallTab1542)

/-- At the node `6` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1542 :
    solveBallOutputCheck 48 6 solveBallTab1542 solveBallNodeOut1542 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1543 : ℕ := kernel_nat% (solveBallGroup 48 7)

/-- At the node `7` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1543 : solveBallRowsCheck 48 7 solveBallTab1543 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1543 : ℕ :=
  kernel_nat% (solveBallBlock 48 7 solveBallTab1543)

/-- At the node `7` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1543 :
    solveBallOutputCheck 48 7 solveBallTab1543 solveBallNodeOut1543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
