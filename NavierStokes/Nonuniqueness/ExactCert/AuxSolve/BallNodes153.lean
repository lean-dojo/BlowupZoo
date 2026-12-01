/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes141

/-!
# The nodes 8 to 15 of the panel 38 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `141` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 38 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1224 : ℕ := kernel_nat% (solveBallGroup 38 8)

/-- At the node `8` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1224 : solveBallRowsCheck 38 8 solveBallTab1224 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1224 : ℕ :=
  kernel_nat% (solveBallBlock 38 8 solveBallTab1224)

/-- At the node `8` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1224 :
    solveBallOutputCheck 38 8 solveBallTab1224 solveBallNodeOut1224 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1225 : ℕ := kernel_nat% (solveBallGroup 38 9)

/-- At the node `9` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1225 : solveBallRowsCheck 38 9 solveBallTab1225 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1225 : ℕ :=
  kernel_nat% (solveBallBlock 38 9 solveBallTab1225)

/-- At the node `9` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1225 :
    solveBallOutputCheck 38 9 solveBallTab1225 solveBallNodeOut1225 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1226 : ℕ := kernel_nat% (solveBallGroup 38 10)

/-- At the node `10` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1226 : solveBallRowsCheck 38 10 solveBallTab1226 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1226 : ℕ :=
  kernel_nat% (solveBallBlock 38 10 solveBallTab1226)

/-- At the node `10` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1226 :
    solveBallOutputCheck 38 10 solveBallTab1226 solveBallNodeOut1226 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1227 : ℕ := kernel_nat% (solveBallGroup 38 11)

/-- At the node `11` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1227 : solveBallRowsCheck 38 11 solveBallTab1227 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1227 : ℕ :=
  kernel_nat% (solveBallBlock 38 11 solveBallTab1227)

/-- At the node `11` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1227 :
    solveBallOutputCheck 38 11 solveBallTab1227 solveBallNodeOut1227 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1228 : ℕ := kernel_nat% (solveBallGroup 38 12)

/-- At the node `12` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1228 : solveBallRowsCheck 38 12 solveBallTab1228 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1228 : ℕ :=
  kernel_nat% (solveBallBlock 38 12 solveBallTab1228)

/-- At the node `12` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1228 :
    solveBallOutputCheck 38 12 solveBallTab1228 solveBallNodeOut1228 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1229 : ℕ := kernel_nat% (solveBallGroup 38 13)

/-- At the node `13` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1229 : solveBallRowsCheck 38 13 solveBallTab1229 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1229 : ℕ :=
  kernel_nat% (solveBallBlock 38 13 solveBallTab1229)

/-- At the node `13` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1229 :
    solveBallOutputCheck 38 13 solveBallTab1229 solveBallNodeOut1229 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1230 : ℕ := kernel_nat% (solveBallGroup 38 14)

/-- At the node `14` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1230 : solveBallRowsCheck 38 14 solveBallTab1230 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1230 : ℕ :=
  kernel_nat% (solveBallBlock 38 14 solveBallTab1230)

/-- At the node `14` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1230 :
    solveBallOutputCheck 38 14 solveBallTab1230 solveBallNodeOut1230 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1231 : ℕ := kernel_nat% (solveBallGroup 38 15)

/-- At the node `15` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1231 : solveBallRowsCheck 38 15 solveBallTab1231 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1231 : ℕ :=
  kernel_nat% (solveBallBlock 38 15 solveBallTab1231)

/-- At the node `15` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1231 :
    solveBallOutputCheck 38 15 solveBallTab1231 solveBallNodeOut1231 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
