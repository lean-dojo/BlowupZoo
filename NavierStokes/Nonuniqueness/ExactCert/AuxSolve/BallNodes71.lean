/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes59

/-!
# The nodes 24 to 31 of the panel 17 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `17`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `59` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 17 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab568 : ℕ := kernel_nat% (solveBallGroup 17 24)

/-- At the node `24` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node568 : solveBallRowsCheck 17 24 solveBallTab568 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut568 : ℕ :=
  kernel_nat% (solveBallBlock 17 24 solveBallTab568)

/-- At the node `24` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node568 :
    solveBallOutputCheck 17 24 solveBallTab568 solveBallNodeOut568 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab569 : ℕ := kernel_nat% (solveBallGroup 17 25)

/-- At the node `25` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node569 : solveBallRowsCheck 17 25 solveBallTab569 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut569 : ℕ :=
  kernel_nat% (solveBallBlock 17 25 solveBallTab569)

/-- At the node `25` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node569 :
    solveBallOutputCheck 17 25 solveBallTab569 solveBallNodeOut569 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab570 : ℕ := kernel_nat% (solveBallGroup 17 26)

/-- At the node `26` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node570 : solveBallRowsCheck 17 26 solveBallTab570 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut570 : ℕ :=
  kernel_nat% (solveBallBlock 17 26 solveBallTab570)

/-- At the node `26` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node570 :
    solveBallOutputCheck 17 26 solveBallTab570 solveBallNodeOut570 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab571 : ℕ := kernel_nat% (solveBallGroup 17 27)

/-- At the node `27` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node571 : solveBallRowsCheck 17 27 solveBallTab571 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut571 : ℕ :=
  kernel_nat% (solveBallBlock 17 27 solveBallTab571)

/-- At the node `27` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node571 :
    solveBallOutputCheck 17 27 solveBallTab571 solveBallNodeOut571 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab572 : ℕ := kernel_nat% (solveBallGroup 17 28)

/-- At the node `28` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node572 : solveBallRowsCheck 17 28 solveBallTab572 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut572 : ℕ :=
  kernel_nat% (solveBallBlock 17 28 solveBallTab572)

/-- At the node `28` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node572 :
    solveBallOutputCheck 17 28 solveBallTab572 solveBallNodeOut572 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab573 : ℕ := kernel_nat% (solveBallGroup 17 29)

/-- At the node `29` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node573 : solveBallRowsCheck 17 29 solveBallTab573 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut573 : ℕ :=
  kernel_nat% (solveBallBlock 17 29 solveBallTab573)

/-- At the node `29` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node573 :
    solveBallOutputCheck 17 29 solveBallTab573 solveBallNodeOut573 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab574 : ℕ := kernel_nat% (solveBallGroup 17 30)

/-- At the node `30` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node574 : solveBallRowsCheck 17 30 solveBallTab574 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut574 : ℕ :=
  kernel_nat% (solveBallBlock 17 30 solveBallTab574)

/-- At the node `30` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node574 :
    solveBallOutputCheck 17 30 solveBallTab574 solveBallNodeOut574 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab575 : ℕ := kernel_nat% (solveBallGroup 17 31)

/-- At the node `31` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node575 : solveBallRowsCheck 17 31 solveBallTab575 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut575 : ℕ :=
  kernel_nat% (solveBallBlock 17 31 solveBallTab575)

/-- At the node `31` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node575 :
    solveBallOutputCheck 17 31 solveBallTab575 solveBallNodeOut575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
