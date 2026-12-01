/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes7

/-!
# The nodes 24 to 31 of the panel 4 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `4`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `7` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 4 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab152 : ℕ := kernel_nat% (solveBallGroup 4 24)

/-- At the node `24` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node152 : solveBallRowsCheck 4 24 solveBallTab152 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut152 : ℕ :=
  kernel_nat% (solveBallBlock 4 24 solveBallTab152)

/-- At the node `24` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node152 :
    solveBallOutputCheck 4 24 solveBallTab152 solveBallNodeOut152 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab153 : ℕ := kernel_nat% (solveBallGroup 4 25)

/-- At the node `25` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node153 : solveBallRowsCheck 4 25 solveBallTab153 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut153 : ℕ :=
  kernel_nat% (solveBallBlock 4 25 solveBallTab153)

/-- At the node `25` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node153 :
    solveBallOutputCheck 4 25 solveBallTab153 solveBallNodeOut153 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab154 : ℕ := kernel_nat% (solveBallGroup 4 26)

/-- At the node `26` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node154 : solveBallRowsCheck 4 26 solveBallTab154 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut154 : ℕ :=
  kernel_nat% (solveBallBlock 4 26 solveBallTab154)

/-- At the node `26` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node154 :
    solveBallOutputCheck 4 26 solveBallTab154 solveBallNodeOut154 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab155 : ℕ := kernel_nat% (solveBallGroup 4 27)

/-- At the node `27` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node155 : solveBallRowsCheck 4 27 solveBallTab155 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut155 : ℕ :=
  kernel_nat% (solveBallBlock 4 27 solveBallTab155)

/-- At the node `27` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node155 :
    solveBallOutputCheck 4 27 solveBallTab155 solveBallNodeOut155 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab156 : ℕ := kernel_nat% (solveBallGroup 4 28)

/-- At the node `28` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node156 : solveBallRowsCheck 4 28 solveBallTab156 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut156 : ℕ :=
  kernel_nat% (solveBallBlock 4 28 solveBallTab156)

/-- At the node `28` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node156 :
    solveBallOutputCheck 4 28 solveBallTab156 solveBallNodeOut156 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab157 : ℕ := kernel_nat% (solveBallGroup 4 29)

/-- At the node `29` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node157 : solveBallRowsCheck 4 29 solveBallTab157 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut157 : ℕ :=
  kernel_nat% (solveBallBlock 4 29 solveBallTab157)

/-- At the node `29` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node157 :
    solveBallOutputCheck 4 29 solveBallTab157 solveBallNodeOut157 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab158 : ℕ := kernel_nat% (solveBallGroup 4 30)

/-- At the node `30` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node158 : solveBallRowsCheck 4 30 solveBallTab158 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut158 : ℕ :=
  kernel_nat% (solveBallBlock 4 30 solveBallTab158)

/-- At the node `30` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node158 :
    solveBallOutputCheck 4 30 solveBallTab158 solveBallNodeOut158 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab159 : ℕ := kernel_nat% (solveBallGroup 4 31)

/-- At the node `31` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node159 : solveBallRowsCheck 4 31 solveBallTab159 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut159 : ℕ :=
  kernel_nat% (solveBallBlock 4 31 solveBallTab159)

/-- At the node `31` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node159 :
    solveBallOutputCheck 4 31 solveBallTab159 solveBallNodeOut159 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
