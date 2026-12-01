/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes100

/-!
# The nodes 0 to 7 of the panel 28 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `28`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `100` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 28 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab896 : ℕ := kernel_nat% (solveBallGroup 28 0)

/-- At the node `0` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node896 : solveBallRowsCheck 28 0 solveBallTab896 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut896 : ℕ :=
  kernel_nat% (solveBallBlock 28 0 solveBallTab896)

/-- At the node `0` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node896 :
    solveBallOutputCheck 28 0 solveBallTab896 solveBallNodeOut896 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab897 : ℕ := kernel_nat% (solveBallGroup 28 1)

/-- At the node `1` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node897 : solveBallRowsCheck 28 1 solveBallTab897 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut897 : ℕ :=
  kernel_nat% (solveBallBlock 28 1 solveBallTab897)

/-- At the node `1` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node897 :
    solveBallOutputCheck 28 1 solveBallTab897 solveBallNodeOut897 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab898 : ℕ := kernel_nat% (solveBallGroup 28 2)

/-- At the node `2` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node898 : solveBallRowsCheck 28 2 solveBallTab898 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut898 : ℕ :=
  kernel_nat% (solveBallBlock 28 2 solveBallTab898)

/-- At the node `2` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node898 :
    solveBallOutputCheck 28 2 solveBallTab898 solveBallNodeOut898 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab899 : ℕ := kernel_nat% (solveBallGroup 28 3)

/-- At the node `3` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node899 : solveBallRowsCheck 28 3 solveBallTab899 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut899 : ℕ :=
  kernel_nat% (solveBallBlock 28 3 solveBallTab899)

/-- At the node `3` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node899 :
    solveBallOutputCheck 28 3 solveBallTab899 solveBallNodeOut899 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab900 : ℕ := kernel_nat% (solveBallGroup 28 4)

/-- At the node `4` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node900 : solveBallRowsCheck 28 4 solveBallTab900 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut900 : ℕ :=
  kernel_nat% (solveBallBlock 28 4 solveBallTab900)

/-- At the node `4` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node900 :
    solveBallOutputCheck 28 4 solveBallTab900 solveBallNodeOut900 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab901 : ℕ := kernel_nat% (solveBallGroup 28 5)

/-- At the node `5` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node901 : solveBallRowsCheck 28 5 solveBallTab901 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut901 : ℕ :=
  kernel_nat% (solveBallBlock 28 5 solveBallTab901)

/-- At the node `5` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node901 :
    solveBallOutputCheck 28 5 solveBallTab901 solveBallNodeOut901 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab902 : ℕ := kernel_nat% (solveBallGroup 28 6)

/-- At the node `6` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node902 : solveBallRowsCheck 28 6 solveBallTab902 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut902 : ℕ :=
  kernel_nat% (solveBallBlock 28 6 solveBallTab902)

/-- At the node `6` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node902 :
    solveBallOutputCheck 28 6 solveBallTab902 solveBallNodeOut902 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab903 : ℕ := kernel_nat% (solveBallGroup 28 7)

/-- At the node `7` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node903 : solveBallRowsCheck 28 7 solveBallTab903 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut903 : ℕ :=
  kernel_nat% (solveBallBlock 28 7 solveBallTab903)

/-- At the node `7` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node903 :
    solveBallOutputCheck 28 7 solveBallTab903 solveBallNodeOut903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
