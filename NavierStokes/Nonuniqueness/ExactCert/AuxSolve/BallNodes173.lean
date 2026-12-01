/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes161

/-!
# The nodes 8 to 15 of the panel 43 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `43`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `161` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 43 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1384 : ℕ := kernel_nat% (solveBallGroup 43 8)

/-- At the node `8` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1384 : solveBallRowsCheck 43 8 solveBallTab1384 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1384 : ℕ :=
  kernel_nat% (solveBallBlock 43 8 solveBallTab1384)

/-- At the node `8` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1384 :
    solveBallOutputCheck 43 8 solveBallTab1384 solveBallNodeOut1384 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1385 : ℕ := kernel_nat% (solveBallGroup 43 9)

/-- At the node `9` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1385 : solveBallRowsCheck 43 9 solveBallTab1385 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1385 : ℕ :=
  kernel_nat% (solveBallBlock 43 9 solveBallTab1385)

/-- At the node `9` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1385 :
    solveBallOutputCheck 43 9 solveBallTab1385 solveBallNodeOut1385 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1386 : ℕ := kernel_nat% (solveBallGroup 43 10)

/-- At the node `10` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1386 : solveBallRowsCheck 43 10 solveBallTab1386 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1386 : ℕ :=
  kernel_nat% (solveBallBlock 43 10 solveBallTab1386)

/-- At the node `10` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1386 :
    solveBallOutputCheck 43 10 solveBallTab1386 solveBallNodeOut1386 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1387 : ℕ := kernel_nat% (solveBallGroup 43 11)

/-- At the node `11` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1387 : solveBallRowsCheck 43 11 solveBallTab1387 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1387 : ℕ :=
  kernel_nat% (solveBallBlock 43 11 solveBallTab1387)

/-- At the node `11` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1387 :
    solveBallOutputCheck 43 11 solveBallTab1387 solveBallNodeOut1387 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1388 : ℕ := kernel_nat% (solveBallGroup 43 12)

/-- At the node `12` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1388 : solveBallRowsCheck 43 12 solveBallTab1388 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1388 : ℕ :=
  kernel_nat% (solveBallBlock 43 12 solveBallTab1388)

/-- At the node `12` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1388 :
    solveBallOutputCheck 43 12 solveBallTab1388 solveBallNodeOut1388 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1389 : ℕ := kernel_nat% (solveBallGroup 43 13)

/-- At the node `13` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1389 : solveBallRowsCheck 43 13 solveBallTab1389 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1389 : ℕ :=
  kernel_nat% (solveBallBlock 43 13 solveBallTab1389)

/-- At the node `13` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1389 :
    solveBallOutputCheck 43 13 solveBallTab1389 solveBallNodeOut1389 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1390 : ℕ := kernel_nat% (solveBallGroup 43 14)

/-- At the node `14` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1390 : solveBallRowsCheck 43 14 solveBallTab1390 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1390 : ℕ :=
  kernel_nat% (solveBallBlock 43 14 solveBallTab1390)

/-- At the node `14` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1390 :
    solveBallOutputCheck 43 14 solveBallTab1390 solveBallNodeOut1390 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1391 : ℕ := kernel_nat% (solveBallGroup 43 15)

/-- At the node `15` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1391 : solveBallRowsCheck 43 15 solveBallTab1391 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1391 : ℕ :=
  kernel_nat% (solveBallBlock 43 15 solveBallTab1391)

/-- At the node `15` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1391 :
    solveBallOutputCheck 43 15 solveBallTab1391 solveBallNodeOut1391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
