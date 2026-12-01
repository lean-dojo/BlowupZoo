/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes55

/-!
# The nodes 24 to 31 of the panel 16 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `16`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `55` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 16 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab536 : ℕ := kernel_nat% (solveBallGroup 16 24)

/-- At the node `24` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node536 : solveBallRowsCheck 16 24 solveBallTab536 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut536 : ℕ :=
  kernel_nat% (solveBallBlock 16 24 solveBallTab536)

/-- At the node `24` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node536 :
    solveBallOutputCheck 16 24 solveBallTab536 solveBallNodeOut536 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab537 : ℕ := kernel_nat% (solveBallGroup 16 25)

/-- At the node `25` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node537 : solveBallRowsCheck 16 25 solveBallTab537 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut537 : ℕ :=
  kernel_nat% (solveBallBlock 16 25 solveBallTab537)

/-- At the node `25` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node537 :
    solveBallOutputCheck 16 25 solveBallTab537 solveBallNodeOut537 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab538 : ℕ := kernel_nat% (solveBallGroup 16 26)

/-- At the node `26` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node538 : solveBallRowsCheck 16 26 solveBallTab538 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut538 : ℕ :=
  kernel_nat% (solveBallBlock 16 26 solveBallTab538)

/-- At the node `26` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node538 :
    solveBallOutputCheck 16 26 solveBallTab538 solveBallNodeOut538 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab539 : ℕ := kernel_nat% (solveBallGroup 16 27)

/-- At the node `27` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node539 : solveBallRowsCheck 16 27 solveBallTab539 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut539 : ℕ :=
  kernel_nat% (solveBallBlock 16 27 solveBallTab539)

/-- At the node `27` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node539 :
    solveBallOutputCheck 16 27 solveBallTab539 solveBallNodeOut539 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab540 : ℕ := kernel_nat% (solveBallGroup 16 28)

/-- At the node `28` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node540 : solveBallRowsCheck 16 28 solveBallTab540 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut540 : ℕ :=
  kernel_nat% (solveBallBlock 16 28 solveBallTab540)

/-- At the node `28` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node540 :
    solveBallOutputCheck 16 28 solveBallTab540 solveBallNodeOut540 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab541 : ℕ := kernel_nat% (solveBallGroup 16 29)

/-- At the node `29` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node541 : solveBallRowsCheck 16 29 solveBallTab541 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut541 : ℕ :=
  kernel_nat% (solveBallBlock 16 29 solveBallTab541)

/-- At the node `29` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node541 :
    solveBallOutputCheck 16 29 solveBallTab541 solveBallNodeOut541 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab542 : ℕ := kernel_nat% (solveBallGroup 16 30)

/-- At the node `30` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node542 : solveBallRowsCheck 16 30 solveBallTab542 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut542 : ℕ :=
  kernel_nat% (solveBallBlock 16 30 solveBallTab542)

/-- At the node `30` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node542 :
    solveBallOutputCheck 16 30 solveBallTab542 solveBallNodeOut542 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab543 : ℕ := kernel_nat% (solveBallGroup 16 31)

/-- At the node `31` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node543 : solveBallRowsCheck 16 31 solveBallTab543 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut543 : ℕ :=
  kernel_nat% (solveBallBlock 16 31 solveBallTab543)

/-- At the node `31` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node543 :
    solveBallOutputCheck 16 31 solveBallTab543 solveBallNodeOut543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
