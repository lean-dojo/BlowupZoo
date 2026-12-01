/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes185

/-!
# The nodes 8 to 15 of the panel 49 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `49`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `185` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 49 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `8` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1576 : ℕ := kernel_nat% (solveBallGroup 49 8)

/-- At the node `8` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1576 : solveBallRowsCheck 49 8 solveBallTab1576 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1576 : ℕ :=
  kernel_nat% (solveBallBlock 49 8 solveBallTab1576)

/-- At the node `8` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1576 :
    solveBallOutputCheck 49 8 solveBallTab1576 solveBallNodeOut1576 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1577 : ℕ := kernel_nat% (solveBallGroup 49 9)

/-- At the node `9` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1577 : solveBallRowsCheck 49 9 solveBallTab1577 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1577 : ℕ :=
  kernel_nat% (solveBallBlock 49 9 solveBallTab1577)

/-- At the node `9` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1577 :
    solveBallOutputCheck 49 9 solveBallTab1577 solveBallNodeOut1577 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1578 : ℕ := kernel_nat% (solveBallGroup 49 10)

/-- At the node `10` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1578 : solveBallRowsCheck 49 10 solveBallTab1578 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1578 : ℕ :=
  kernel_nat% (solveBallBlock 49 10 solveBallTab1578)

/-- At the node `10` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1578 :
    solveBallOutputCheck 49 10 solveBallTab1578 solveBallNodeOut1578 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1579 : ℕ := kernel_nat% (solveBallGroup 49 11)

/-- At the node `11` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1579 : solveBallRowsCheck 49 11 solveBallTab1579 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1579 : ℕ :=
  kernel_nat% (solveBallBlock 49 11 solveBallTab1579)

/-- At the node `11` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1579 :
    solveBallOutputCheck 49 11 solveBallTab1579 solveBallNodeOut1579 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1580 : ℕ := kernel_nat% (solveBallGroup 49 12)

/-- At the node `12` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1580 : solveBallRowsCheck 49 12 solveBallTab1580 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1580 : ℕ :=
  kernel_nat% (solveBallBlock 49 12 solveBallTab1580)

/-- At the node `12` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1580 :
    solveBallOutputCheck 49 12 solveBallTab1580 solveBallNodeOut1580 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1581 : ℕ := kernel_nat% (solveBallGroup 49 13)

/-- At the node `13` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1581 : solveBallRowsCheck 49 13 solveBallTab1581 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1581 : ℕ :=
  kernel_nat% (solveBallBlock 49 13 solveBallTab1581)

/-- At the node `13` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1581 :
    solveBallOutputCheck 49 13 solveBallTab1581 solveBallNodeOut1581 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1582 : ℕ := kernel_nat% (solveBallGroup 49 14)

/-- At the node `14` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1582 : solveBallRowsCheck 49 14 solveBallTab1582 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1582 : ℕ :=
  kernel_nat% (solveBallBlock 49 14 solveBallTab1582)

/-- At the node `14` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1582 :
    solveBallOutputCheck 49 14 solveBallTab1582 solveBallNodeOut1582 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1583 : ℕ := kernel_nat% (solveBallGroup 49 15)

/-- At the node `15` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1583 : solveBallRowsCheck 49 15 solveBallTab1583 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1583 : ℕ :=
  kernel_nat% (solveBallBlock 49 15 solveBallTab1583)

/-- At the node `15` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1583 :
    solveBallOutputCheck 49 15 solveBallTab1583 solveBallNodeOut1583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
