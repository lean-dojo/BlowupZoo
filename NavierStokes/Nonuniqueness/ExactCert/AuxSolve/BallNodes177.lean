/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes165

/-!
# The nodes 8 to 15 of the panel 44 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `44`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `165` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 44 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1416 : ℕ := kernel_nat% (solveBallGroup 44 8)

/-- At the node `8` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1416 : solveBallRowsCheck 44 8 solveBallTab1416 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1416 : ℕ :=
  kernel_nat% (solveBallBlock 44 8 solveBallTab1416)

/-- At the node `8` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1416 :
    solveBallOutputCheck 44 8 solveBallTab1416 solveBallNodeOut1416 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1417 : ℕ := kernel_nat% (solveBallGroup 44 9)

/-- At the node `9` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1417 : solveBallRowsCheck 44 9 solveBallTab1417 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1417 : ℕ :=
  kernel_nat% (solveBallBlock 44 9 solveBallTab1417)

/-- At the node `9` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1417 :
    solveBallOutputCheck 44 9 solveBallTab1417 solveBallNodeOut1417 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1418 : ℕ := kernel_nat% (solveBallGroup 44 10)

/-- At the node `10` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1418 : solveBallRowsCheck 44 10 solveBallTab1418 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1418 : ℕ :=
  kernel_nat% (solveBallBlock 44 10 solveBallTab1418)

/-- At the node `10` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1418 :
    solveBallOutputCheck 44 10 solveBallTab1418 solveBallNodeOut1418 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1419 : ℕ := kernel_nat% (solveBallGroup 44 11)

/-- At the node `11` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1419 : solveBallRowsCheck 44 11 solveBallTab1419 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1419 : ℕ :=
  kernel_nat% (solveBallBlock 44 11 solveBallTab1419)

/-- At the node `11` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1419 :
    solveBallOutputCheck 44 11 solveBallTab1419 solveBallNodeOut1419 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1420 : ℕ := kernel_nat% (solveBallGroup 44 12)

/-- At the node `12` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1420 : solveBallRowsCheck 44 12 solveBallTab1420 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1420 : ℕ :=
  kernel_nat% (solveBallBlock 44 12 solveBallTab1420)

/-- At the node `12` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1420 :
    solveBallOutputCheck 44 12 solveBallTab1420 solveBallNodeOut1420 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1421 : ℕ := kernel_nat% (solveBallGroup 44 13)

/-- At the node `13` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1421 : solveBallRowsCheck 44 13 solveBallTab1421 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1421 : ℕ :=
  kernel_nat% (solveBallBlock 44 13 solveBallTab1421)

/-- At the node `13` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1421 :
    solveBallOutputCheck 44 13 solveBallTab1421 solveBallNodeOut1421 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1422 : ℕ := kernel_nat% (solveBallGroup 44 14)

/-- At the node `14` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1422 : solveBallRowsCheck 44 14 solveBallTab1422 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1422 : ℕ :=
  kernel_nat% (solveBallBlock 44 14 solveBallTab1422)

/-- At the node `14` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1422 :
    solveBallOutputCheck 44 14 solveBallTab1422 solveBallNodeOut1422 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1423 : ℕ := kernel_nat% (solveBallGroup 44 15)

/-- At the node `15` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1423 : solveBallRowsCheck 44 15 solveBallTab1423 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1423 : ℕ :=
  kernel_nat% (solveBallBlock 44 15 solveBallTab1423)

/-- At the node `15` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1423 :
    solveBallOutputCheck 44 15 solveBallTab1423 solveBallNodeOut1423 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
