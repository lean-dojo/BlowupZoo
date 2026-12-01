/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes179

/-!
# The nodes 24 to 31 of the panel 47 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `47`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `179` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 47 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1528 : ℕ := kernel_nat% (solveBallGroup 47 24)

/-- At the node `24` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1528 : solveBallRowsCheck 47 24 solveBallTab1528 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1528 : ℕ :=
  kernel_nat% (solveBallBlock 47 24 solveBallTab1528)

/-- At the node `24` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1528 :
    solveBallOutputCheck 47 24 solveBallTab1528 solveBallNodeOut1528 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1529 : ℕ := kernel_nat% (solveBallGroup 47 25)

/-- At the node `25` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1529 : solveBallRowsCheck 47 25 solveBallTab1529 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1529 : ℕ :=
  kernel_nat% (solveBallBlock 47 25 solveBallTab1529)

/-- At the node `25` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1529 :
    solveBallOutputCheck 47 25 solveBallTab1529 solveBallNodeOut1529 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1530 : ℕ := kernel_nat% (solveBallGroup 47 26)

/-- At the node `26` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1530 : solveBallRowsCheck 47 26 solveBallTab1530 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1530 : ℕ :=
  kernel_nat% (solveBallBlock 47 26 solveBallTab1530)

/-- At the node `26` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1530 :
    solveBallOutputCheck 47 26 solveBallTab1530 solveBallNodeOut1530 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1531 : ℕ := kernel_nat% (solveBallGroup 47 27)

/-- At the node `27` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1531 : solveBallRowsCheck 47 27 solveBallTab1531 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1531 : ℕ :=
  kernel_nat% (solveBallBlock 47 27 solveBallTab1531)

/-- At the node `27` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1531 :
    solveBallOutputCheck 47 27 solveBallTab1531 solveBallNodeOut1531 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1532 : ℕ := kernel_nat% (solveBallGroup 47 28)

/-- At the node `28` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1532 : solveBallRowsCheck 47 28 solveBallTab1532 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1532 : ℕ :=
  kernel_nat% (solveBallBlock 47 28 solveBallTab1532)

/-- At the node `28` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1532 :
    solveBallOutputCheck 47 28 solveBallTab1532 solveBallNodeOut1532 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1533 : ℕ := kernel_nat% (solveBallGroup 47 29)

/-- At the node `29` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1533 : solveBallRowsCheck 47 29 solveBallTab1533 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1533 : ℕ :=
  kernel_nat% (solveBallBlock 47 29 solveBallTab1533)

/-- At the node `29` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1533 :
    solveBallOutputCheck 47 29 solveBallTab1533 solveBallNodeOut1533 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1534 : ℕ := kernel_nat% (solveBallGroup 47 30)

/-- At the node `30` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1534 : solveBallRowsCheck 47 30 solveBallTab1534 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1534 : ℕ :=
  kernel_nat% (solveBallBlock 47 30 solveBallTab1534)

/-- At the node `30` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1534 :
    solveBallOutputCheck 47 30 solveBallTab1534 solveBallNodeOut1534 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1535 : ℕ := kernel_nat% (solveBallGroup 47 31)

/-- At the node `31` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1535 : solveBallRowsCheck 47 31 solveBallTab1535 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1535 : ℕ :=
  kernel_nat% (solveBallBlock 47 31 solveBallTab1535)

/-- At the node `31` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1535 :
    solveBallOutputCheck 47 31 solveBallTab1535 solveBallNodeOut1535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
