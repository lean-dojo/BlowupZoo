/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes140

/-!
# The nodes 0 to 7 of the panel 38 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `38`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `140` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 38 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1216 : ℕ := kernel_nat% (solveBallGroup 38 0)

/-- At the node `0` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1216 : solveBallRowsCheck 38 0 solveBallTab1216 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1216 : ℕ :=
  kernel_nat% (solveBallBlock 38 0 solveBallTab1216)

/-- At the node `0` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1216 :
    solveBallOutputCheck 38 0 solveBallTab1216 solveBallNodeOut1216 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1217 : ℕ := kernel_nat% (solveBallGroup 38 1)

/-- At the node `1` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1217 : solveBallRowsCheck 38 1 solveBallTab1217 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1217 : ℕ :=
  kernel_nat% (solveBallBlock 38 1 solveBallTab1217)

/-- At the node `1` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1217 :
    solveBallOutputCheck 38 1 solveBallTab1217 solveBallNodeOut1217 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1218 : ℕ := kernel_nat% (solveBallGroup 38 2)

/-- At the node `2` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1218 : solveBallRowsCheck 38 2 solveBallTab1218 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1218 : ℕ :=
  kernel_nat% (solveBallBlock 38 2 solveBallTab1218)

/-- At the node `2` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1218 :
    solveBallOutputCheck 38 2 solveBallTab1218 solveBallNodeOut1218 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1219 : ℕ := kernel_nat% (solveBallGroup 38 3)

/-- At the node `3` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1219 : solveBallRowsCheck 38 3 solveBallTab1219 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1219 : ℕ :=
  kernel_nat% (solveBallBlock 38 3 solveBallTab1219)

/-- At the node `3` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1219 :
    solveBallOutputCheck 38 3 solveBallTab1219 solveBallNodeOut1219 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1220 : ℕ := kernel_nat% (solveBallGroup 38 4)

/-- At the node `4` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1220 : solveBallRowsCheck 38 4 solveBallTab1220 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1220 : ℕ :=
  kernel_nat% (solveBallBlock 38 4 solveBallTab1220)

/-- At the node `4` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1220 :
    solveBallOutputCheck 38 4 solveBallTab1220 solveBallNodeOut1220 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1221 : ℕ := kernel_nat% (solveBallGroup 38 5)

/-- At the node `5` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1221 : solveBallRowsCheck 38 5 solveBallTab1221 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1221 : ℕ :=
  kernel_nat% (solveBallBlock 38 5 solveBallTab1221)

/-- At the node `5` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1221 :
    solveBallOutputCheck 38 5 solveBallTab1221 solveBallNodeOut1221 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1222 : ℕ := kernel_nat% (solveBallGroup 38 6)

/-- At the node `6` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1222 : solveBallRowsCheck 38 6 solveBallTab1222 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1222 : ℕ :=
  kernel_nat% (solveBallBlock 38 6 solveBallTab1222)

/-- At the node `6` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1222 :
    solveBallOutputCheck 38 6 solveBallTab1222 solveBallNodeOut1222 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1223 : ℕ := kernel_nat% (solveBallGroup 38 7)

/-- At the node `7` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1223 : solveBallRowsCheck 38 7 solveBallTab1223 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1223 : ℕ :=
  kernel_nat% (solveBallBlock 38 7 solveBallTab1223)

/-- At the node `7` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1223 :
    solveBallOutputCheck 38 7 solveBallTab1223 solveBallNodeOut1223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
