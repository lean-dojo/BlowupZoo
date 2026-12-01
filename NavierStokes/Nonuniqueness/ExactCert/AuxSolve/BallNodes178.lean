/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes166

/-!
# The nodes 16 to 23 of the panel 44 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `44`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `166` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 44 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1424 : ℕ := kernel_nat% (solveBallGroup 44 16)

/-- At the node `16` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1424 : solveBallRowsCheck 44 16 solveBallTab1424 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1424 : ℕ :=
  kernel_nat% (solveBallBlock 44 16 solveBallTab1424)

/-- At the node `16` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1424 :
    solveBallOutputCheck 44 16 solveBallTab1424 solveBallNodeOut1424 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1425 : ℕ := kernel_nat% (solveBallGroup 44 17)

/-- At the node `17` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1425 : solveBallRowsCheck 44 17 solveBallTab1425 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1425 : ℕ :=
  kernel_nat% (solveBallBlock 44 17 solveBallTab1425)

/-- At the node `17` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1425 :
    solveBallOutputCheck 44 17 solveBallTab1425 solveBallNodeOut1425 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1426 : ℕ := kernel_nat% (solveBallGroup 44 18)

/-- At the node `18` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1426 : solveBallRowsCheck 44 18 solveBallTab1426 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1426 : ℕ :=
  kernel_nat% (solveBallBlock 44 18 solveBallTab1426)

/-- At the node `18` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1426 :
    solveBallOutputCheck 44 18 solveBallTab1426 solveBallNodeOut1426 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1427 : ℕ := kernel_nat% (solveBallGroup 44 19)

/-- At the node `19` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1427 : solveBallRowsCheck 44 19 solveBallTab1427 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1427 : ℕ :=
  kernel_nat% (solveBallBlock 44 19 solveBallTab1427)

/-- At the node `19` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1427 :
    solveBallOutputCheck 44 19 solveBallTab1427 solveBallNodeOut1427 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1428 : ℕ := kernel_nat% (solveBallGroup 44 20)

/-- At the node `20` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1428 : solveBallRowsCheck 44 20 solveBallTab1428 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1428 : ℕ :=
  kernel_nat% (solveBallBlock 44 20 solveBallTab1428)

/-- At the node `20` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1428 :
    solveBallOutputCheck 44 20 solveBallTab1428 solveBallNodeOut1428 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1429 : ℕ := kernel_nat% (solveBallGroup 44 21)

/-- At the node `21` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1429 : solveBallRowsCheck 44 21 solveBallTab1429 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1429 : ℕ :=
  kernel_nat% (solveBallBlock 44 21 solveBallTab1429)

/-- At the node `21` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1429 :
    solveBallOutputCheck 44 21 solveBallTab1429 solveBallNodeOut1429 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1430 : ℕ := kernel_nat% (solveBallGroup 44 22)

/-- At the node `22` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1430 : solveBallRowsCheck 44 22 solveBallTab1430 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1430 : ℕ :=
  kernel_nat% (solveBallBlock 44 22 solveBallTab1430)

/-- At the node `22` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1430 :
    solveBallOutputCheck 44 22 solveBallTab1430 solveBallNodeOut1430 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1431 : ℕ := kernel_nat% (solveBallGroup 44 23)

/-- At the node `23` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1431 : solveBallRowsCheck 44 23 solveBallTab1431 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1431 : ℕ :=
  kernel_nat% (solveBallBlock 44 23 solveBallTab1431)

/-- At the node `23` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1431 :
    solveBallOutputCheck 44 23 solveBallTab1431 solveBallNodeOut1431 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
