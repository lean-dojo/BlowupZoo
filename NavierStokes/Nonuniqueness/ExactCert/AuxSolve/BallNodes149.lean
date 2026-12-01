/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes137

/-!
# The nodes 8 to 15 of the panel 37 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `137` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 37 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `8` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1192 : ℕ := kernel_nat% (solveBallGroup 37 8)

/-- At the node `8` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1192 : solveBallRowsCheck 37 8 solveBallTab1192 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1192 : ℕ :=
  kernel_nat% (solveBallBlock 37 8 solveBallTab1192)

/-- At the node `8` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1192 :
    solveBallOutputCheck 37 8 solveBallTab1192 solveBallNodeOut1192 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1193 : ℕ := kernel_nat% (solveBallGroup 37 9)

/-- At the node `9` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1193 : solveBallRowsCheck 37 9 solveBallTab1193 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1193 : ℕ :=
  kernel_nat% (solveBallBlock 37 9 solveBallTab1193)

/-- At the node `9` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1193 :
    solveBallOutputCheck 37 9 solveBallTab1193 solveBallNodeOut1193 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1194 : ℕ := kernel_nat% (solveBallGroup 37 10)

/-- At the node `10` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1194 : solveBallRowsCheck 37 10 solveBallTab1194 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1194 : ℕ :=
  kernel_nat% (solveBallBlock 37 10 solveBallTab1194)

/-- At the node `10` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1194 :
    solveBallOutputCheck 37 10 solveBallTab1194 solveBallNodeOut1194 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1195 : ℕ := kernel_nat% (solveBallGroup 37 11)

/-- At the node `11` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1195 : solveBallRowsCheck 37 11 solveBallTab1195 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1195 : ℕ :=
  kernel_nat% (solveBallBlock 37 11 solveBallTab1195)

/-- At the node `11` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1195 :
    solveBallOutputCheck 37 11 solveBallTab1195 solveBallNodeOut1195 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1196 : ℕ := kernel_nat% (solveBallGroup 37 12)

/-- At the node `12` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1196 : solveBallRowsCheck 37 12 solveBallTab1196 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1196 : ℕ :=
  kernel_nat% (solveBallBlock 37 12 solveBallTab1196)

/-- At the node `12` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1196 :
    solveBallOutputCheck 37 12 solveBallTab1196 solveBallNodeOut1196 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1197 : ℕ := kernel_nat% (solveBallGroup 37 13)

/-- At the node `13` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1197 : solveBallRowsCheck 37 13 solveBallTab1197 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1197 : ℕ :=
  kernel_nat% (solveBallBlock 37 13 solveBallTab1197)

/-- At the node `13` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1197 :
    solveBallOutputCheck 37 13 solveBallTab1197 solveBallNodeOut1197 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1198 : ℕ := kernel_nat% (solveBallGroup 37 14)

/-- At the node `14` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1198 : solveBallRowsCheck 37 14 solveBallTab1198 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1198 : ℕ :=
  kernel_nat% (solveBallBlock 37 14 solveBallTab1198)

/-- At the node `14` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1198 :
    solveBallOutputCheck 37 14 solveBallTab1198 solveBallNodeOut1198 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1199 : ℕ := kernel_nat% (solveBallGroup 37 15)

/-- At the node `15` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1199 : solveBallRowsCheck 37 15 solveBallTab1199 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1199 : ℕ :=
  kernel_nat% (solveBallBlock 37 15 solveBallTab1199)

/-- At the node `15` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1199 :
    solveBallOutputCheck 37 15 solveBallTab1199 solveBallNodeOut1199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
