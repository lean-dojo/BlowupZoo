/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes63

/-!
# The nodes 24 to 31 of the panel 18 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `18`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `63` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 18 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab600 : ℕ := kernel_nat% (solveBallGroup 18 24)

/-- At the node `24` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node600 : solveBallRowsCheck 18 24 solveBallTab600 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut600 : ℕ :=
  kernel_nat% (solveBallBlock 18 24 solveBallTab600)

/-- At the node `24` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node600 :
    solveBallOutputCheck 18 24 solveBallTab600 solveBallNodeOut600 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab601 : ℕ := kernel_nat% (solveBallGroup 18 25)

/-- At the node `25` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node601 : solveBallRowsCheck 18 25 solveBallTab601 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut601 : ℕ :=
  kernel_nat% (solveBallBlock 18 25 solveBallTab601)

/-- At the node `25` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node601 :
    solveBallOutputCheck 18 25 solveBallTab601 solveBallNodeOut601 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab602 : ℕ := kernel_nat% (solveBallGroup 18 26)

/-- At the node `26` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node602 : solveBallRowsCheck 18 26 solveBallTab602 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut602 : ℕ :=
  kernel_nat% (solveBallBlock 18 26 solveBallTab602)

/-- At the node `26` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node602 :
    solveBallOutputCheck 18 26 solveBallTab602 solveBallNodeOut602 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab603 : ℕ := kernel_nat% (solveBallGroup 18 27)

/-- At the node `27` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node603 : solveBallRowsCheck 18 27 solveBallTab603 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut603 : ℕ :=
  kernel_nat% (solveBallBlock 18 27 solveBallTab603)

/-- At the node `27` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node603 :
    solveBallOutputCheck 18 27 solveBallTab603 solveBallNodeOut603 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab604 : ℕ := kernel_nat% (solveBallGroup 18 28)

/-- At the node `28` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node604 : solveBallRowsCheck 18 28 solveBallTab604 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut604 : ℕ :=
  kernel_nat% (solveBallBlock 18 28 solveBallTab604)

/-- At the node `28` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node604 :
    solveBallOutputCheck 18 28 solveBallTab604 solveBallNodeOut604 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab605 : ℕ := kernel_nat% (solveBallGroup 18 29)

/-- At the node `29` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node605 : solveBallRowsCheck 18 29 solveBallTab605 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut605 : ℕ :=
  kernel_nat% (solveBallBlock 18 29 solveBallTab605)

/-- At the node `29` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node605 :
    solveBallOutputCheck 18 29 solveBallTab605 solveBallNodeOut605 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab606 : ℕ := kernel_nat% (solveBallGroup 18 30)

/-- At the node `30` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node606 : solveBallRowsCheck 18 30 solveBallTab606 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut606 : ℕ :=
  kernel_nat% (solveBallBlock 18 30 solveBallTab606)

/-- At the node `30` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node606 :
    solveBallOutputCheck 18 30 solveBallTab606 solveBallNodeOut606 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab607 : ℕ := kernel_nat% (solveBallGroup 18 31)

/-- At the node `31` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node607 : solveBallRowsCheck 18 31 solveBallTab607 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut607 : ℕ :=
  kernel_nat% (solveBallBlock 18 31 solveBallTab607)

/-- At the node `31` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node607 :
    solveBallOutputCheck 18 31 solveBallTab607 solveBallNodeOut607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
