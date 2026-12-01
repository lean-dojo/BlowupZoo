/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes190

/-!
# The nodes 16 to 23 of the panel 50 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `50`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `190` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 50 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1616 : ℕ := kernel_nat% (solveBallGroup 50 16)

/-- At the node `16` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1616 : solveBallRowsCheck 50 16 solveBallTab1616 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1616 : ℕ :=
  kernel_nat% (solveBallBlock 50 16 solveBallTab1616)

/-- At the node `16` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1616 :
    solveBallOutputCheck 50 16 solveBallTab1616 solveBallNodeOut1616 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1617 : ℕ := kernel_nat% (solveBallGroup 50 17)

/-- At the node `17` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1617 : solveBallRowsCheck 50 17 solveBallTab1617 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1617 : ℕ :=
  kernel_nat% (solveBallBlock 50 17 solveBallTab1617)

/-- At the node `17` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1617 :
    solveBallOutputCheck 50 17 solveBallTab1617 solveBallNodeOut1617 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1618 : ℕ := kernel_nat% (solveBallGroup 50 18)

/-- At the node `18` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1618 : solveBallRowsCheck 50 18 solveBallTab1618 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1618 : ℕ :=
  kernel_nat% (solveBallBlock 50 18 solveBallTab1618)

/-- At the node `18` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1618 :
    solveBallOutputCheck 50 18 solveBallTab1618 solveBallNodeOut1618 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1619 : ℕ := kernel_nat% (solveBallGroup 50 19)

/-- At the node `19` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1619 : solveBallRowsCheck 50 19 solveBallTab1619 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1619 : ℕ :=
  kernel_nat% (solveBallBlock 50 19 solveBallTab1619)

/-- At the node `19` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1619 :
    solveBallOutputCheck 50 19 solveBallTab1619 solveBallNodeOut1619 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1620 : ℕ := kernel_nat% (solveBallGroup 50 20)

/-- At the node `20` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1620 : solveBallRowsCheck 50 20 solveBallTab1620 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1620 : ℕ :=
  kernel_nat% (solveBallBlock 50 20 solveBallTab1620)

/-- At the node `20` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1620 :
    solveBallOutputCheck 50 20 solveBallTab1620 solveBallNodeOut1620 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1621 : ℕ := kernel_nat% (solveBallGroup 50 21)

/-- At the node `21` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1621 : solveBallRowsCheck 50 21 solveBallTab1621 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1621 : ℕ :=
  kernel_nat% (solveBallBlock 50 21 solveBallTab1621)

/-- At the node `21` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1621 :
    solveBallOutputCheck 50 21 solveBallTab1621 solveBallNodeOut1621 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1622 : ℕ := kernel_nat% (solveBallGroup 50 22)

/-- At the node `22` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1622 : solveBallRowsCheck 50 22 solveBallTab1622 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1622 : ℕ :=
  kernel_nat% (solveBallBlock 50 22 solveBallTab1622)

/-- At the node `22` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1622 :
    solveBallOutputCheck 50 22 solveBallTab1622 solveBallNodeOut1622 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1623 : ℕ := kernel_nat% (solveBallGroup 50 23)

/-- At the node `23` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1623 : solveBallRowsCheck 50 23 solveBallTab1623 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1623 : ℕ :=
  kernel_nat% (solveBallBlock 50 23 solveBallTab1623)

/-- At the node `23` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1623 :
    solveBallOutputCheck 50 23 solveBallTab1623 solveBallNodeOut1623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
