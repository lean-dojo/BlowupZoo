/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes236

/-!
# The nodes 0 to 7 of the panel 62 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `62`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `236` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 62 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1984 : ℕ := kernel_nat% (solveBallGroup 62 0)

/-- At the node `0` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1984 : solveBallRowsCheck 62 0 solveBallTab1984 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1984 : ℕ :=
  kernel_nat% (solveBallBlock 62 0 solveBallTab1984)

/-- At the node `0` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1984 :
    solveBallOutputCheck 62 0 solveBallTab1984 solveBallNodeOut1984 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1985 : ℕ := kernel_nat% (solveBallGroup 62 1)

/-- At the node `1` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1985 : solveBallRowsCheck 62 1 solveBallTab1985 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1985 : ℕ :=
  kernel_nat% (solveBallBlock 62 1 solveBallTab1985)

/-- At the node `1` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1985 :
    solveBallOutputCheck 62 1 solveBallTab1985 solveBallNodeOut1985 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1986 : ℕ := kernel_nat% (solveBallGroup 62 2)

/-- At the node `2` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1986 : solveBallRowsCheck 62 2 solveBallTab1986 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1986 : ℕ :=
  kernel_nat% (solveBallBlock 62 2 solveBallTab1986)

/-- At the node `2` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1986 :
    solveBallOutputCheck 62 2 solveBallTab1986 solveBallNodeOut1986 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1987 : ℕ := kernel_nat% (solveBallGroup 62 3)

/-- At the node `3` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1987 : solveBallRowsCheck 62 3 solveBallTab1987 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1987 : ℕ :=
  kernel_nat% (solveBallBlock 62 3 solveBallTab1987)

/-- At the node `3` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1987 :
    solveBallOutputCheck 62 3 solveBallTab1987 solveBallNodeOut1987 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1988 : ℕ := kernel_nat% (solveBallGroup 62 4)

/-- At the node `4` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1988 : solveBallRowsCheck 62 4 solveBallTab1988 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1988 : ℕ :=
  kernel_nat% (solveBallBlock 62 4 solveBallTab1988)

/-- At the node `4` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1988 :
    solveBallOutputCheck 62 4 solveBallTab1988 solveBallNodeOut1988 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1989 : ℕ := kernel_nat% (solveBallGroup 62 5)

/-- At the node `5` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1989 : solveBallRowsCheck 62 5 solveBallTab1989 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1989 : ℕ :=
  kernel_nat% (solveBallBlock 62 5 solveBallTab1989)

/-- At the node `5` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1989 :
    solveBallOutputCheck 62 5 solveBallTab1989 solveBallNodeOut1989 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1990 : ℕ := kernel_nat% (solveBallGroup 62 6)

/-- At the node `6` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1990 : solveBallRowsCheck 62 6 solveBallTab1990 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1990 : ℕ :=
  kernel_nat% (solveBallBlock 62 6 solveBallTab1990)

/-- At the node `6` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1990 :
    solveBallOutputCheck 62 6 solveBallTab1990 solveBallNodeOut1990 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1991 : ℕ := kernel_nat% (solveBallGroup 62 7)

/-- At the node `7` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1991 : solveBallRowsCheck 62 7 solveBallTab1991 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1991 : ℕ :=
  kernel_nat% (solveBallBlock 62 7 solveBallTab1991)

/-- At the node `7` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1991 :
    solveBallOutputCheck 62 7 solveBallTab1991 solveBallNodeOut1991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
