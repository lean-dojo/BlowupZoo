/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes194

/-!
# The nodes 16 to 23 of the panel 51 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `51`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `194` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 51 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `16` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1648 : ℕ := kernel_nat% (solveBallGroup 51 16)

/-- At the node `16` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1648 : solveBallRowsCheck 51 16 solveBallTab1648 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1648 : ℕ :=
  kernel_nat% (solveBallBlock 51 16 solveBallTab1648)

/-- At the node `16` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1648 :
    solveBallOutputCheck 51 16 solveBallTab1648 solveBallNodeOut1648 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1649 : ℕ := kernel_nat% (solveBallGroup 51 17)

/-- At the node `17` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1649 : solveBallRowsCheck 51 17 solveBallTab1649 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1649 : ℕ :=
  kernel_nat% (solveBallBlock 51 17 solveBallTab1649)

/-- At the node `17` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1649 :
    solveBallOutputCheck 51 17 solveBallTab1649 solveBallNodeOut1649 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1650 : ℕ := kernel_nat% (solveBallGroup 51 18)

/-- At the node `18` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1650 : solveBallRowsCheck 51 18 solveBallTab1650 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1650 : ℕ :=
  kernel_nat% (solveBallBlock 51 18 solveBallTab1650)

/-- At the node `18` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1650 :
    solveBallOutputCheck 51 18 solveBallTab1650 solveBallNodeOut1650 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1651 : ℕ := kernel_nat% (solveBallGroup 51 19)

/-- At the node `19` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1651 : solveBallRowsCheck 51 19 solveBallTab1651 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1651 : ℕ :=
  kernel_nat% (solveBallBlock 51 19 solveBallTab1651)

/-- At the node `19` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1651 :
    solveBallOutputCheck 51 19 solveBallTab1651 solveBallNodeOut1651 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1652 : ℕ := kernel_nat% (solveBallGroup 51 20)

/-- At the node `20` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1652 : solveBallRowsCheck 51 20 solveBallTab1652 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1652 : ℕ :=
  kernel_nat% (solveBallBlock 51 20 solveBallTab1652)

/-- At the node `20` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1652 :
    solveBallOutputCheck 51 20 solveBallTab1652 solveBallNodeOut1652 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1653 : ℕ := kernel_nat% (solveBallGroup 51 21)

/-- At the node `21` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1653 : solveBallRowsCheck 51 21 solveBallTab1653 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1653 : ℕ :=
  kernel_nat% (solveBallBlock 51 21 solveBallTab1653)

/-- At the node `21` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1653 :
    solveBallOutputCheck 51 21 solveBallTab1653 solveBallNodeOut1653 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1654 : ℕ := kernel_nat% (solveBallGroup 51 22)

/-- At the node `22` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1654 : solveBallRowsCheck 51 22 solveBallTab1654 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1654 : ℕ :=
  kernel_nat% (solveBallBlock 51 22 solveBallTab1654)

/-- At the node `22` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1654 :
    solveBallOutputCheck 51 22 solveBallTab1654 solveBallNodeOut1654 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1655 : ℕ := kernel_nat% (solveBallGroup 51 23)

/-- At the node `23` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1655 : solveBallRowsCheck 51 23 solveBallTab1655 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1655 : ℕ :=
  kernel_nat% (solveBallBlock 51 23 solveBallTab1655)

/-- At the node `23` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1655 :
    solveBallOutputCheck 51 23 solveBallTab1655 solveBallNodeOut1655 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
