/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes79

/-!
# The nodes 24 to 31 of the panel 22 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `22`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `79` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 22 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab728 : ℕ := kernel_nat% (solveBallGroup 22 24)

/-- At the node `24` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node728 : solveBallRowsCheck 22 24 solveBallTab728 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut728 : ℕ :=
  kernel_nat% (solveBallBlock 22 24 solveBallTab728)

/-- At the node `24` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node728 :
    solveBallOutputCheck 22 24 solveBallTab728 solveBallNodeOut728 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab729 : ℕ := kernel_nat% (solveBallGroup 22 25)

/-- At the node `25` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node729 : solveBallRowsCheck 22 25 solveBallTab729 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut729 : ℕ :=
  kernel_nat% (solveBallBlock 22 25 solveBallTab729)

/-- At the node `25` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node729 :
    solveBallOutputCheck 22 25 solveBallTab729 solveBallNodeOut729 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab730 : ℕ := kernel_nat% (solveBallGroup 22 26)

/-- At the node `26` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node730 : solveBallRowsCheck 22 26 solveBallTab730 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut730 : ℕ :=
  kernel_nat% (solveBallBlock 22 26 solveBallTab730)

/-- At the node `26` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node730 :
    solveBallOutputCheck 22 26 solveBallTab730 solveBallNodeOut730 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab731 : ℕ := kernel_nat% (solveBallGroup 22 27)

/-- At the node `27` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node731 : solveBallRowsCheck 22 27 solveBallTab731 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut731 : ℕ :=
  kernel_nat% (solveBallBlock 22 27 solveBallTab731)

/-- At the node `27` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node731 :
    solveBallOutputCheck 22 27 solveBallTab731 solveBallNodeOut731 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab732 : ℕ := kernel_nat% (solveBallGroup 22 28)

/-- At the node `28` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node732 : solveBallRowsCheck 22 28 solveBallTab732 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut732 : ℕ :=
  kernel_nat% (solveBallBlock 22 28 solveBallTab732)

/-- At the node `28` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node732 :
    solveBallOutputCheck 22 28 solveBallTab732 solveBallNodeOut732 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab733 : ℕ := kernel_nat% (solveBallGroup 22 29)

/-- At the node `29` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node733 : solveBallRowsCheck 22 29 solveBallTab733 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut733 : ℕ :=
  kernel_nat% (solveBallBlock 22 29 solveBallTab733)

/-- At the node `29` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node733 :
    solveBallOutputCheck 22 29 solveBallTab733 solveBallNodeOut733 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab734 : ℕ := kernel_nat% (solveBallGroup 22 30)

/-- At the node `30` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node734 : solveBallRowsCheck 22 30 solveBallTab734 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut734 : ℕ :=
  kernel_nat% (solveBallBlock 22 30 solveBallTab734)

/-- At the node `30` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node734 :
    solveBallOutputCheck 22 30 solveBallTab734 solveBallNodeOut734 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab735 : ℕ := kernel_nat% (solveBallGroup 22 31)

/-- At the node `31` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node735 : solveBallRowsCheck 22 31 solveBallTab735 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut735 : ℕ :=
  kernel_nat% (solveBallBlock 22 31 solveBallTab735)

/-- At the node `31` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node735 :
    solveBallOutputCheck 22 31 solveBallTab735 solveBallNodeOut735 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
