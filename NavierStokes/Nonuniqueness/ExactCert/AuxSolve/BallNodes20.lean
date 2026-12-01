/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes8

/-!
# The nodes 0 to 7 of the panel 5 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `5`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `8` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 5 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab160 : ℕ := kernel_nat% (solveBallGroup 5 0)

/-- At the node `0` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node160 : solveBallRowsCheck 5 0 solveBallTab160 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut160 : ℕ :=
  kernel_nat% (solveBallBlock 5 0 solveBallTab160)

/-- At the node `0` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node160 :
    solveBallOutputCheck 5 0 solveBallTab160 solveBallNodeOut160 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab161 : ℕ := kernel_nat% (solveBallGroup 5 1)

/-- At the node `1` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node161 : solveBallRowsCheck 5 1 solveBallTab161 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut161 : ℕ :=
  kernel_nat% (solveBallBlock 5 1 solveBallTab161)

/-- At the node `1` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node161 :
    solveBallOutputCheck 5 1 solveBallTab161 solveBallNodeOut161 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab162 : ℕ := kernel_nat% (solveBallGroup 5 2)

/-- At the node `2` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node162 : solveBallRowsCheck 5 2 solveBallTab162 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut162 : ℕ :=
  kernel_nat% (solveBallBlock 5 2 solveBallTab162)

/-- At the node `2` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node162 :
    solveBallOutputCheck 5 2 solveBallTab162 solveBallNodeOut162 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab163 : ℕ := kernel_nat% (solveBallGroup 5 3)

/-- At the node `3` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node163 : solveBallRowsCheck 5 3 solveBallTab163 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut163 : ℕ :=
  kernel_nat% (solveBallBlock 5 3 solveBallTab163)

/-- At the node `3` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node163 :
    solveBallOutputCheck 5 3 solveBallTab163 solveBallNodeOut163 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab164 : ℕ := kernel_nat% (solveBallGroup 5 4)

/-- At the node `4` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node164 : solveBallRowsCheck 5 4 solveBallTab164 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut164 : ℕ :=
  kernel_nat% (solveBallBlock 5 4 solveBallTab164)

/-- At the node `4` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node164 :
    solveBallOutputCheck 5 4 solveBallTab164 solveBallNodeOut164 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab165 : ℕ := kernel_nat% (solveBallGroup 5 5)

/-- At the node `5` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node165 : solveBallRowsCheck 5 5 solveBallTab165 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut165 : ℕ :=
  kernel_nat% (solveBallBlock 5 5 solveBallTab165)

/-- At the node `5` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node165 :
    solveBallOutputCheck 5 5 solveBallTab165 solveBallNodeOut165 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab166 : ℕ := kernel_nat% (solveBallGroup 5 6)

/-- At the node `6` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node166 : solveBallRowsCheck 5 6 solveBallTab166 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut166 : ℕ :=
  kernel_nat% (solveBallBlock 5 6 solveBallTab166)

/-- At the node `6` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node166 :
    solveBallOutputCheck 5 6 solveBallTab166 solveBallNodeOut166 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab167 : ℕ := kernel_nat% (solveBallGroup 5 7)

/-- At the node `7` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node167 : solveBallRowsCheck 5 7 solveBallTab167 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut167 : ℕ :=
  kernel_nat% (solveBallBlock 5 7 solveBallTab167)

/-- At the node `7` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node167 :
    solveBallOutputCheck 5 7 solveBallTab167 solveBallNodeOut167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
