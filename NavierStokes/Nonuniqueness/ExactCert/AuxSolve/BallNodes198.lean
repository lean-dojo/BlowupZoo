/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes186

/-!
# The nodes 16 to 23 of the panel 49 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `186` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 49 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1584 : ℕ := kernel_nat% (solveBallGroup 49 16)

/-- At the node `16` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1584 : solveBallRowsCheck 49 16 solveBallTab1584 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1584 : ℕ :=
  kernel_nat% (solveBallBlock 49 16 solveBallTab1584)

/-- At the node `16` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1584 :
    solveBallOutputCheck 49 16 solveBallTab1584 solveBallNodeOut1584 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1585 : ℕ := kernel_nat% (solveBallGroup 49 17)

/-- At the node `17` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1585 : solveBallRowsCheck 49 17 solveBallTab1585 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1585 : ℕ :=
  kernel_nat% (solveBallBlock 49 17 solveBallTab1585)

/-- At the node `17` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1585 :
    solveBallOutputCheck 49 17 solveBallTab1585 solveBallNodeOut1585 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1586 : ℕ := kernel_nat% (solveBallGroup 49 18)

/-- At the node `18` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1586 : solveBallRowsCheck 49 18 solveBallTab1586 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1586 : ℕ :=
  kernel_nat% (solveBallBlock 49 18 solveBallTab1586)

/-- At the node `18` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1586 :
    solveBallOutputCheck 49 18 solveBallTab1586 solveBallNodeOut1586 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1587 : ℕ := kernel_nat% (solveBallGroup 49 19)

/-- At the node `19` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1587 : solveBallRowsCheck 49 19 solveBallTab1587 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1587 : ℕ :=
  kernel_nat% (solveBallBlock 49 19 solveBallTab1587)

/-- At the node `19` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1587 :
    solveBallOutputCheck 49 19 solveBallTab1587 solveBallNodeOut1587 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1588 : ℕ := kernel_nat% (solveBallGroup 49 20)

/-- At the node `20` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1588 : solveBallRowsCheck 49 20 solveBallTab1588 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1588 : ℕ :=
  kernel_nat% (solveBallBlock 49 20 solveBallTab1588)

/-- At the node `20` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1588 :
    solveBallOutputCheck 49 20 solveBallTab1588 solveBallNodeOut1588 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1589 : ℕ := kernel_nat% (solveBallGroup 49 21)

/-- At the node `21` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1589 : solveBallRowsCheck 49 21 solveBallTab1589 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1589 : ℕ :=
  kernel_nat% (solveBallBlock 49 21 solveBallTab1589)

/-- At the node `21` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1589 :
    solveBallOutputCheck 49 21 solveBallTab1589 solveBallNodeOut1589 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1590 : ℕ := kernel_nat% (solveBallGroup 49 22)

/-- At the node `22` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1590 : solveBallRowsCheck 49 22 solveBallTab1590 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1590 : ℕ :=
  kernel_nat% (solveBallBlock 49 22 solveBallTab1590)

/-- At the node `22` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1590 :
    solveBallOutputCheck 49 22 solveBallTab1590 solveBallNodeOut1590 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1591 : ℕ := kernel_nat% (solveBallGroup 49 23)

/-- At the node `23` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1591 : solveBallRowsCheck 49 23 solveBallTab1591 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1591 : ℕ :=
  kernel_nat% (solveBallBlock 49 23 solveBallTab1591)

/-- At the node `23` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1591 :
    solveBallOutputCheck 49 23 solveBallTab1591 solveBallNodeOut1591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
