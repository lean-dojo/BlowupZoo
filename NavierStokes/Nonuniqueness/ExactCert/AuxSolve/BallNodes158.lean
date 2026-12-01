/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes146

/-!
# The nodes 16 to 23 of the panel 39 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `39`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `146` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 39 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1264 : ℕ := kernel_nat% (solveBallGroup 39 16)

/-- At the node `16` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1264 : solveBallRowsCheck 39 16 solveBallTab1264 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1264 : ℕ :=
  kernel_nat% (solveBallBlock 39 16 solveBallTab1264)

/-- At the node `16` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1264 :
    solveBallOutputCheck 39 16 solveBallTab1264 solveBallNodeOut1264 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1265 : ℕ := kernel_nat% (solveBallGroup 39 17)

/-- At the node `17` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1265 : solveBallRowsCheck 39 17 solveBallTab1265 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1265 : ℕ :=
  kernel_nat% (solveBallBlock 39 17 solveBallTab1265)

/-- At the node `17` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1265 :
    solveBallOutputCheck 39 17 solveBallTab1265 solveBallNodeOut1265 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1266 : ℕ := kernel_nat% (solveBallGroup 39 18)

/-- At the node `18` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1266 : solveBallRowsCheck 39 18 solveBallTab1266 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1266 : ℕ :=
  kernel_nat% (solveBallBlock 39 18 solveBallTab1266)

/-- At the node `18` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1266 :
    solveBallOutputCheck 39 18 solveBallTab1266 solveBallNodeOut1266 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1267 : ℕ := kernel_nat% (solveBallGroup 39 19)

/-- At the node `19` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1267 : solveBallRowsCheck 39 19 solveBallTab1267 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1267 : ℕ :=
  kernel_nat% (solveBallBlock 39 19 solveBallTab1267)

/-- At the node `19` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1267 :
    solveBallOutputCheck 39 19 solveBallTab1267 solveBallNodeOut1267 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1268 : ℕ := kernel_nat% (solveBallGroup 39 20)

/-- At the node `20` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1268 : solveBallRowsCheck 39 20 solveBallTab1268 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1268 : ℕ :=
  kernel_nat% (solveBallBlock 39 20 solveBallTab1268)

/-- At the node `20` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1268 :
    solveBallOutputCheck 39 20 solveBallTab1268 solveBallNodeOut1268 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1269 : ℕ := kernel_nat% (solveBallGroup 39 21)

/-- At the node `21` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1269 : solveBallRowsCheck 39 21 solveBallTab1269 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1269 : ℕ :=
  kernel_nat% (solveBallBlock 39 21 solveBallTab1269)

/-- At the node `21` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1269 :
    solveBallOutputCheck 39 21 solveBallTab1269 solveBallNodeOut1269 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1270 : ℕ := kernel_nat% (solveBallGroup 39 22)

/-- At the node `22` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1270 : solveBallRowsCheck 39 22 solveBallTab1270 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1270 : ℕ :=
  kernel_nat% (solveBallBlock 39 22 solveBallTab1270)

/-- At the node `22` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1270 :
    solveBallOutputCheck 39 22 solveBallTab1270 solveBallNodeOut1270 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1271 : ℕ := kernel_nat% (solveBallGroup 39 23)

/-- At the node `23` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1271 : solveBallRowsCheck 39 23 solveBallTab1271 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1271 : ℕ :=
  kernel_nat% (solveBallBlock 39 23 solveBallTab1271)

/-- At the node `23` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1271 :
    solveBallOutputCheck 39 23 solveBallTab1271 solveBallNodeOut1271 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
