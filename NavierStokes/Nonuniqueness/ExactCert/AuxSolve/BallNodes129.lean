/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes117

/-!
# The nodes 8 to 15 of the panel 32 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `32`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `117` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 32 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1032 : ℕ := kernel_nat% (solveBallGroup 32 8)

/-- At the node `8` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1032 : solveBallRowsCheck 32 8 solveBallTab1032 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1032 : ℕ :=
  kernel_nat% (solveBallBlock 32 8 solveBallTab1032)

/-- At the node `8` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1032 :
    solveBallOutputCheck 32 8 solveBallTab1032 solveBallNodeOut1032 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1033 : ℕ := kernel_nat% (solveBallGroup 32 9)

/-- At the node `9` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1033 : solveBallRowsCheck 32 9 solveBallTab1033 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1033 : ℕ :=
  kernel_nat% (solveBallBlock 32 9 solveBallTab1033)

/-- At the node `9` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1033 :
    solveBallOutputCheck 32 9 solveBallTab1033 solveBallNodeOut1033 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1034 : ℕ := kernel_nat% (solveBallGroup 32 10)

/-- At the node `10` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1034 : solveBallRowsCheck 32 10 solveBallTab1034 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1034 : ℕ :=
  kernel_nat% (solveBallBlock 32 10 solveBallTab1034)

/-- At the node `10` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1034 :
    solveBallOutputCheck 32 10 solveBallTab1034 solveBallNodeOut1034 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1035 : ℕ := kernel_nat% (solveBallGroup 32 11)

/-- At the node `11` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1035 : solveBallRowsCheck 32 11 solveBallTab1035 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1035 : ℕ :=
  kernel_nat% (solveBallBlock 32 11 solveBallTab1035)

/-- At the node `11` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1035 :
    solveBallOutputCheck 32 11 solveBallTab1035 solveBallNodeOut1035 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1036 : ℕ := kernel_nat% (solveBallGroup 32 12)

/-- At the node `12` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1036 : solveBallRowsCheck 32 12 solveBallTab1036 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1036 : ℕ :=
  kernel_nat% (solveBallBlock 32 12 solveBallTab1036)

/-- At the node `12` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1036 :
    solveBallOutputCheck 32 12 solveBallTab1036 solveBallNodeOut1036 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1037 : ℕ := kernel_nat% (solveBallGroup 32 13)

/-- At the node `13` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1037 : solveBallRowsCheck 32 13 solveBallTab1037 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1037 : ℕ :=
  kernel_nat% (solveBallBlock 32 13 solveBallTab1037)

/-- At the node `13` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1037 :
    solveBallOutputCheck 32 13 solveBallTab1037 solveBallNodeOut1037 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1038 : ℕ := kernel_nat% (solveBallGroup 32 14)

/-- At the node `14` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1038 : solveBallRowsCheck 32 14 solveBallTab1038 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1038 : ℕ :=
  kernel_nat% (solveBallBlock 32 14 solveBallTab1038)

/-- At the node `14` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1038 :
    solveBallOutputCheck 32 14 solveBallTab1038 solveBallNodeOut1038 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1039 : ℕ := kernel_nat% (solveBallGroup 32 15)

/-- At the node `15` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1039 : solveBallRowsCheck 32 15 solveBallTab1039 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1039 : ℕ :=
  kernel_nat% (solveBallBlock 32 15 solveBallTab1039)

/-- At the node `15` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1039 :
    solveBallOutputCheck 32 15 solveBallTab1039 solveBallNodeOut1039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
