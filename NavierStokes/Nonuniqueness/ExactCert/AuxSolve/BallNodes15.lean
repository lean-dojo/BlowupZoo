/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes3

/-!
# The nodes 24 to 31 of the panel 3 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `3`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `3` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 3 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab120 : ℕ := kernel_nat% (solveBallGroup 3 24)

/-- At the node `24` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node120 : solveBallRowsCheck 3 24 solveBallTab120 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut120 : ℕ :=
  kernel_nat% (solveBallBlock 3 24 solveBallTab120)

/-- At the node `24` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node120 :
    solveBallOutputCheck 3 24 solveBallTab120 solveBallNodeOut120 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab121 : ℕ := kernel_nat% (solveBallGroup 3 25)

/-- At the node `25` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node121 : solveBallRowsCheck 3 25 solveBallTab121 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut121 : ℕ :=
  kernel_nat% (solveBallBlock 3 25 solveBallTab121)

/-- At the node `25` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node121 :
    solveBallOutputCheck 3 25 solveBallTab121 solveBallNodeOut121 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab122 : ℕ := kernel_nat% (solveBallGroup 3 26)

/-- At the node `26` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node122 : solveBallRowsCheck 3 26 solveBallTab122 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut122 : ℕ :=
  kernel_nat% (solveBallBlock 3 26 solveBallTab122)

/-- At the node `26` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node122 :
    solveBallOutputCheck 3 26 solveBallTab122 solveBallNodeOut122 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab123 : ℕ := kernel_nat% (solveBallGroup 3 27)

/-- At the node `27` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node123 : solveBallRowsCheck 3 27 solveBallTab123 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut123 : ℕ :=
  kernel_nat% (solveBallBlock 3 27 solveBallTab123)

/-- At the node `27` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node123 :
    solveBallOutputCheck 3 27 solveBallTab123 solveBallNodeOut123 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab124 : ℕ := kernel_nat% (solveBallGroup 3 28)

/-- At the node `28` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node124 : solveBallRowsCheck 3 28 solveBallTab124 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut124 : ℕ :=
  kernel_nat% (solveBallBlock 3 28 solveBallTab124)

/-- At the node `28` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node124 :
    solveBallOutputCheck 3 28 solveBallTab124 solveBallNodeOut124 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab125 : ℕ := kernel_nat% (solveBallGroup 3 29)

/-- At the node `29` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node125 : solveBallRowsCheck 3 29 solveBallTab125 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut125 : ℕ :=
  kernel_nat% (solveBallBlock 3 29 solveBallTab125)

/-- At the node `29` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node125 :
    solveBallOutputCheck 3 29 solveBallTab125 solveBallNodeOut125 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab126 : ℕ := kernel_nat% (solveBallGroup 3 30)

/-- At the node `30` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node126 : solveBallRowsCheck 3 30 solveBallTab126 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut126 : ℕ :=
  kernel_nat% (solveBallBlock 3 30 solveBallTab126)

/-- At the node `30` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node126 :
    solveBallOutputCheck 3 30 solveBallTab126 solveBallNodeOut126 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab127 : ℕ := kernel_nat% (solveBallGroup 3 31)

/-- At the node `31` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node127 : solveBallRowsCheck 3 31 solveBallTab127 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut127 : ℕ :=
  kernel_nat% (solveBallBlock 3 31 solveBallTab127)

/-- At the node `31` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node127 :
    solveBallOutputCheck 3 31 solveBallTab127 solveBallNodeOut127 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
