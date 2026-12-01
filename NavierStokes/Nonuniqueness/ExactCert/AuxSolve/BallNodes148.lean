/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes136

/-!
# The nodes 0 to 7 of the panel 37 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `37`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `136` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 37 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1184 : ℕ := kernel_nat% (solveBallGroup 37 0)

/-- At the node `0` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1184 : solveBallRowsCheck 37 0 solveBallTab1184 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1184 : ℕ :=
  kernel_nat% (solveBallBlock 37 0 solveBallTab1184)

/-- At the node `0` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1184 :
    solveBallOutputCheck 37 0 solveBallTab1184 solveBallNodeOut1184 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1185 : ℕ := kernel_nat% (solveBallGroup 37 1)

/-- At the node `1` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1185 : solveBallRowsCheck 37 1 solveBallTab1185 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1185 : ℕ :=
  kernel_nat% (solveBallBlock 37 1 solveBallTab1185)

/-- At the node `1` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1185 :
    solveBallOutputCheck 37 1 solveBallTab1185 solveBallNodeOut1185 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1186 : ℕ := kernel_nat% (solveBallGroup 37 2)

/-- At the node `2` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1186 : solveBallRowsCheck 37 2 solveBallTab1186 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1186 : ℕ :=
  kernel_nat% (solveBallBlock 37 2 solveBallTab1186)

/-- At the node `2` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1186 :
    solveBallOutputCheck 37 2 solveBallTab1186 solveBallNodeOut1186 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1187 : ℕ := kernel_nat% (solveBallGroup 37 3)

/-- At the node `3` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1187 : solveBallRowsCheck 37 3 solveBallTab1187 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1187 : ℕ :=
  kernel_nat% (solveBallBlock 37 3 solveBallTab1187)

/-- At the node `3` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1187 :
    solveBallOutputCheck 37 3 solveBallTab1187 solveBallNodeOut1187 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1188 : ℕ := kernel_nat% (solveBallGroup 37 4)

/-- At the node `4` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1188 : solveBallRowsCheck 37 4 solveBallTab1188 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1188 : ℕ :=
  kernel_nat% (solveBallBlock 37 4 solveBallTab1188)

/-- At the node `4` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1188 :
    solveBallOutputCheck 37 4 solveBallTab1188 solveBallNodeOut1188 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1189 : ℕ := kernel_nat% (solveBallGroup 37 5)

/-- At the node `5` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1189 : solveBallRowsCheck 37 5 solveBallTab1189 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1189 : ℕ :=
  kernel_nat% (solveBallBlock 37 5 solveBallTab1189)

/-- At the node `5` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1189 :
    solveBallOutputCheck 37 5 solveBallTab1189 solveBallNodeOut1189 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1190 : ℕ := kernel_nat% (solveBallGroup 37 6)

/-- At the node `6` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1190 : solveBallRowsCheck 37 6 solveBallTab1190 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1190 : ℕ :=
  kernel_nat% (solveBallBlock 37 6 solveBallTab1190)

/-- At the node `6` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1190 :
    solveBallOutputCheck 37 6 solveBallTab1190 solveBallNodeOut1190 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1191 : ℕ := kernel_nat% (solveBallGroup 37 7)

/-- At the node `7` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1191 : solveBallRowsCheck 37 7 solveBallTab1191 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1191 : ℕ :=
  kernel_nat% (solveBallBlock 37 7 solveBallTab1191)

/-- At the node `7` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1191 :
    solveBallOutputCheck 37 7 solveBallTab1191 solveBallNodeOut1191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
