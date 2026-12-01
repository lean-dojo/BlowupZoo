/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes191

/-!
# The nodes 24 to 31 of the panel 50 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `191` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 50 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1624 : ℕ := kernel_nat% (solveBallGroup 50 24)

/-- At the node `24` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1624 : solveBallRowsCheck 50 24 solveBallTab1624 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1624 : ℕ :=
  kernel_nat% (solveBallBlock 50 24 solveBallTab1624)

/-- At the node `24` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1624 :
    solveBallOutputCheck 50 24 solveBallTab1624 solveBallNodeOut1624 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1625 : ℕ := kernel_nat% (solveBallGroup 50 25)

/-- At the node `25` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1625 : solveBallRowsCheck 50 25 solveBallTab1625 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1625 : ℕ :=
  kernel_nat% (solveBallBlock 50 25 solveBallTab1625)

/-- At the node `25` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1625 :
    solveBallOutputCheck 50 25 solveBallTab1625 solveBallNodeOut1625 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1626 : ℕ := kernel_nat% (solveBallGroup 50 26)

/-- At the node `26` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1626 : solveBallRowsCheck 50 26 solveBallTab1626 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1626 : ℕ :=
  kernel_nat% (solveBallBlock 50 26 solveBallTab1626)

/-- At the node `26` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1626 :
    solveBallOutputCheck 50 26 solveBallTab1626 solveBallNodeOut1626 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1627 : ℕ := kernel_nat% (solveBallGroup 50 27)

/-- At the node `27` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1627 : solveBallRowsCheck 50 27 solveBallTab1627 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1627 : ℕ :=
  kernel_nat% (solveBallBlock 50 27 solveBallTab1627)

/-- At the node `27` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1627 :
    solveBallOutputCheck 50 27 solveBallTab1627 solveBallNodeOut1627 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1628 : ℕ := kernel_nat% (solveBallGroup 50 28)

/-- At the node `28` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1628 : solveBallRowsCheck 50 28 solveBallTab1628 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1628 : ℕ :=
  kernel_nat% (solveBallBlock 50 28 solveBallTab1628)

/-- At the node `28` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1628 :
    solveBallOutputCheck 50 28 solveBallTab1628 solveBallNodeOut1628 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1629 : ℕ := kernel_nat% (solveBallGroup 50 29)

/-- At the node `29` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1629 : solveBallRowsCheck 50 29 solveBallTab1629 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1629 : ℕ :=
  kernel_nat% (solveBallBlock 50 29 solveBallTab1629)

/-- At the node `29` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1629 :
    solveBallOutputCheck 50 29 solveBallTab1629 solveBallNodeOut1629 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1630 : ℕ := kernel_nat% (solveBallGroup 50 30)

/-- At the node `30` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1630 : solveBallRowsCheck 50 30 solveBallTab1630 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1630 : ℕ :=
  kernel_nat% (solveBallBlock 50 30 solveBallTab1630)

/-- At the node `30` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1630 :
    solveBallOutputCheck 50 30 solveBallTab1630 solveBallNodeOut1630 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1631 : ℕ := kernel_nat% (solveBallGroup 50 31)

/-- At the node `31` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1631 : solveBallRowsCheck 50 31 solveBallTab1631 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1631 : ℕ :=
  kernel_nat% (solveBallBlock 50 31 solveBallTab1631)

/-- At the node `31` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1631 :
    solveBallOutputCheck 50 31 solveBallTab1631 solveBallNodeOut1631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
