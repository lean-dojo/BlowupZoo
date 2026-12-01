/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes138

/-!
# The nodes 16 to 23 of the panel 37 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `138` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 37 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `16` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1200 : ℕ := kernel_nat% (solveBallGroup 37 16)

/-- At the node `16` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1200 : solveBallRowsCheck 37 16 solveBallTab1200 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1200 : ℕ :=
  kernel_nat% (solveBallBlock 37 16 solveBallTab1200)

/-- At the node `16` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1200 :
    solveBallOutputCheck 37 16 solveBallTab1200 solveBallNodeOut1200 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1201 : ℕ := kernel_nat% (solveBallGroup 37 17)

/-- At the node `17` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1201 : solveBallRowsCheck 37 17 solveBallTab1201 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1201 : ℕ :=
  kernel_nat% (solveBallBlock 37 17 solveBallTab1201)

/-- At the node `17` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1201 :
    solveBallOutputCheck 37 17 solveBallTab1201 solveBallNodeOut1201 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1202 : ℕ := kernel_nat% (solveBallGroup 37 18)

/-- At the node `18` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1202 : solveBallRowsCheck 37 18 solveBallTab1202 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1202 : ℕ :=
  kernel_nat% (solveBallBlock 37 18 solveBallTab1202)

/-- At the node `18` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1202 :
    solveBallOutputCheck 37 18 solveBallTab1202 solveBallNodeOut1202 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1203 : ℕ := kernel_nat% (solveBallGroup 37 19)

/-- At the node `19` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1203 : solveBallRowsCheck 37 19 solveBallTab1203 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1203 : ℕ :=
  kernel_nat% (solveBallBlock 37 19 solveBallTab1203)

/-- At the node `19` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1203 :
    solveBallOutputCheck 37 19 solveBallTab1203 solveBallNodeOut1203 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1204 : ℕ := kernel_nat% (solveBallGroup 37 20)

/-- At the node `20` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1204 : solveBallRowsCheck 37 20 solveBallTab1204 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1204 : ℕ :=
  kernel_nat% (solveBallBlock 37 20 solveBallTab1204)

/-- At the node `20` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1204 :
    solveBallOutputCheck 37 20 solveBallTab1204 solveBallNodeOut1204 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1205 : ℕ := kernel_nat% (solveBallGroup 37 21)

/-- At the node `21` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1205 : solveBallRowsCheck 37 21 solveBallTab1205 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1205 : ℕ :=
  kernel_nat% (solveBallBlock 37 21 solveBallTab1205)

/-- At the node `21` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1205 :
    solveBallOutputCheck 37 21 solveBallTab1205 solveBallNodeOut1205 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1206 : ℕ := kernel_nat% (solveBallGroup 37 22)

/-- At the node `22` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1206 : solveBallRowsCheck 37 22 solveBallTab1206 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1206 : ℕ :=
  kernel_nat% (solveBallBlock 37 22 solveBallTab1206)

/-- At the node `22` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1206 :
    solveBallOutputCheck 37 22 solveBallTab1206 solveBallNodeOut1206 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `37`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1207 : ℕ := kernel_nat% (solveBallGroup 37 23)

/-- At the node `23` of the panel `37` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1207 : solveBallRowsCheck 37 23 solveBallTab1207 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `37` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1207 : ℕ :=
  kernel_nat% (solveBallBlock 37 23 solveBallTab1207)

/-- At the node `23` of the panel `37` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1207 :
    solveBallOutputCheck 37 23 solveBallTab1207 solveBallNodeOut1207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
