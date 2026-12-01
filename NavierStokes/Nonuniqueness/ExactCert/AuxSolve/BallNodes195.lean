/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes183

/-!
# The nodes 24 to 31 of the panel 48 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `183` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 48 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `24` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1560 : ℕ := kernel_nat% (solveBallGroup 48 24)

/-- At the node `24` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1560 : solveBallRowsCheck 48 24 solveBallTab1560 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1560 : ℕ :=
  kernel_nat% (solveBallBlock 48 24 solveBallTab1560)

/-- At the node `24` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1560 :
    solveBallOutputCheck 48 24 solveBallTab1560 solveBallNodeOut1560 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1561 : ℕ := kernel_nat% (solveBallGroup 48 25)

/-- At the node `25` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1561 : solveBallRowsCheck 48 25 solveBallTab1561 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1561 : ℕ :=
  kernel_nat% (solveBallBlock 48 25 solveBallTab1561)

/-- At the node `25` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1561 :
    solveBallOutputCheck 48 25 solveBallTab1561 solveBallNodeOut1561 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1562 : ℕ := kernel_nat% (solveBallGroup 48 26)

/-- At the node `26` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1562 : solveBallRowsCheck 48 26 solveBallTab1562 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1562 : ℕ :=
  kernel_nat% (solveBallBlock 48 26 solveBallTab1562)

/-- At the node `26` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1562 :
    solveBallOutputCheck 48 26 solveBallTab1562 solveBallNodeOut1562 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1563 : ℕ := kernel_nat% (solveBallGroup 48 27)

/-- At the node `27` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1563 : solveBallRowsCheck 48 27 solveBallTab1563 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1563 : ℕ :=
  kernel_nat% (solveBallBlock 48 27 solveBallTab1563)

/-- At the node `27` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1563 :
    solveBallOutputCheck 48 27 solveBallTab1563 solveBallNodeOut1563 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1564 : ℕ := kernel_nat% (solveBallGroup 48 28)

/-- At the node `28` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1564 : solveBallRowsCheck 48 28 solveBallTab1564 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1564 : ℕ :=
  kernel_nat% (solveBallBlock 48 28 solveBallTab1564)

/-- At the node `28` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1564 :
    solveBallOutputCheck 48 28 solveBallTab1564 solveBallNodeOut1564 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1565 : ℕ := kernel_nat% (solveBallGroup 48 29)

/-- At the node `29` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1565 : solveBallRowsCheck 48 29 solveBallTab1565 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1565 : ℕ :=
  kernel_nat% (solveBallBlock 48 29 solveBallTab1565)

/-- At the node `29` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1565 :
    solveBallOutputCheck 48 29 solveBallTab1565 solveBallNodeOut1565 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1566 : ℕ := kernel_nat% (solveBallGroup 48 30)

/-- At the node `30` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1566 : solveBallRowsCheck 48 30 solveBallTab1566 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1566 : ℕ :=
  kernel_nat% (solveBallBlock 48 30 solveBallTab1566)

/-- At the node `30` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1566 :
    solveBallOutputCheck 48 30 solveBallTab1566 solveBallNodeOut1566 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1567 : ℕ := kernel_nat% (solveBallGroup 48 31)

/-- At the node `31` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1567 : solveBallRowsCheck 48 31 solveBallTab1567 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1567 : ℕ :=
  kernel_nat% (solveBallBlock 48 31 solveBallTab1567)

/-- At the node `31` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1567 :
    solveBallOutputCheck 48 31 solveBallTab1567 solveBallNodeOut1567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
