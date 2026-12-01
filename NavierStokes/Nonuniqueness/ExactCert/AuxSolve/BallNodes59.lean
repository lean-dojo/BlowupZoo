/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes47

/-!
# The nodes 24 to 31 of the panel 14 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `14`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `47` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 14 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab472 : ℕ := kernel_nat% (solveBallGroup 14 24)

/-- At the node `24` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node472 : solveBallRowsCheck 14 24 solveBallTab472 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut472 : ℕ :=
  kernel_nat% (solveBallBlock 14 24 solveBallTab472)

/-- At the node `24` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node472 :
    solveBallOutputCheck 14 24 solveBallTab472 solveBallNodeOut472 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab473 : ℕ := kernel_nat% (solveBallGroup 14 25)

/-- At the node `25` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node473 : solveBallRowsCheck 14 25 solveBallTab473 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut473 : ℕ :=
  kernel_nat% (solveBallBlock 14 25 solveBallTab473)

/-- At the node `25` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node473 :
    solveBallOutputCheck 14 25 solveBallTab473 solveBallNodeOut473 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab474 : ℕ := kernel_nat% (solveBallGroup 14 26)

/-- At the node `26` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node474 : solveBallRowsCheck 14 26 solveBallTab474 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut474 : ℕ :=
  kernel_nat% (solveBallBlock 14 26 solveBallTab474)

/-- At the node `26` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node474 :
    solveBallOutputCheck 14 26 solveBallTab474 solveBallNodeOut474 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab475 : ℕ := kernel_nat% (solveBallGroup 14 27)

/-- At the node `27` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node475 : solveBallRowsCheck 14 27 solveBallTab475 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut475 : ℕ :=
  kernel_nat% (solveBallBlock 14 27 solveBallTab475)

/-- At the node `27` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node475 :
    solveBallOutputCheck 14 27 solveBallTab475 solveBallNodeOut475 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab476 : ℕ := kernel_nat% (solveBallGroup 14 28)

/-- At the node `28` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node476 : solveBallRowsCheck 14 28 solveBallTab476 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut476 : ℕ :=
  kernel_nat% (solveBallBlock 14 28 solveBallTab476)

/-- At the node `28` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node476 :
    solveBallOutputCheck 14 28 solveBallTab476 solveBallNodeOut476 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab477 : ℕ := kernel_nat% (solveBallGroup 14 29)

/-- At the node `29` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node477 : solveBallRowsCheck 14 29 solveBallTab477 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut477 : ℕ :=
  kernel_nat% (solveBallBlock 14 29 solveBallTab477)

/-- At the node `29` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node477 :
    solveBallOutputCheck 14 29 solveBallTab477 solveBallNodeOut477 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab478 : ℕ := kernel_nat% (solveBallGroup 14 30)

/-- At the node `30` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node478 : solveBallRowsCheck 14 30 solveBallTab478 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut478 : ℕ :=
  kernel_nat% (solveBallBlock 14 30 solveBallTab478)

/-- At the node `30` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node478 :
    solveBallOutputCheck 14 30 solveBallTab478 solveBallNodeOut478 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab479 : ℕ := kernel_nat% (solveBallGroup 14 31)

/-- At the node `31` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node479 : solveBallRowsCheck 14 31 solveBallTab479 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut479 : ℕ :=
  kernel_nat% (solveBallBlock 14 31 solveBallTab479)

/-- At the node `31` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node479 :
    solveBallOutputCheck 14 31 solveBallTab479 solveBallNodeOut479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
