/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes125

/-!
# The nodes 8 to 15 of the panel 34 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `34`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `125` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 34 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1096 : ℕ := kernel_nat% (solveBallGroup 34 8)

/-- At the node `8` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1096 : solveBallRowsCheck 34 8 solveBallTab1096 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1096 : ℕ :=
  kernel_nat% (solveBallBlock 34 8 solveBallTab1096)

/-- At the node `8` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1096 :
    solveBallOutputCheck 34 8 solveBallTab1096 solveBallNodeOut1096 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1097 : ℕ := kernel_nat% (solveBallGroup 34 9)

/-- At the node `9` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1097 : solveBallRowsCheck 34 9 solveBallTab1097 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1097 : ℕ :=
  kernel_nat% (solveBallBlock 34 9 solveBallTab1097)

/-- At the node `9` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1097 :
    solveBallOutputCheck 34 9 solveBallTab1097 solveBallNodeOut1097 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1098 : ℕ := kernel_nat% (solveBallGroup 34 10)

/-- At the node `10` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1098 : solveBallRowsCheck 34 10 solveBallTab1098 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1098 : ℕ :=
  kernel_nat% (solveBallBlock 34 10 solveBallTab1098)

/-- At the node `10` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1098 :
    solveBallOutputCheck 34 10 solveBallTab1098 solveBallNodeOut1098 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1099 : ℕ := kernel_nat% (solveBallGroup 34 11)

/-- At the node `11` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1099 : solveBallRowsCheck 34 11 solveBallTab1099 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1099 : ℕ :=
  kernel_nat% (solveBallBlock 34 11 solveBallTab1099)

/-- At the node `11` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1099 :
    solveBallOutputCheck 34 11 solveBallTab1099 solveBallNodeOut1099 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1100 : ℕ := kernel_nat% (solveBallGroup 34 12)

/-- At the node `12` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1100 : solveBallRowsCheck 34 12 solveBallTab1100 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1100 : ℕ :=
  kernel_nat% (solveBallBlock 34 12 solveBallTab1100)

/-- At the node `12` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1100 :
    solveBallOutputCheck 34 12 solveBallTab1100 solveBallNodeOut1100 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1101 : ℕ := kernel_nat% (solveBallGroup 34 13)

/-- At the node `13` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1101 : solveBallRowsCheck 34 13 solveBallTab1101 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1101 : ℕ :=
  kernel_nat% (solveBallBlock 34 13 solveBallTab1101)

/-- At the node `13` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1101 :
    solveBallOutputCheck 34 13 solveBallTab1101 solveBallNodeOut1101 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1102 : ℕ := kernel_nat% (solveBallGroup 34 14)

/-- At the node `14` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1102 : solveBallRowsCheck 34 14 solveBallTab1102 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1102 : ℕ :=
  kernel_nat% (solveBallBlock 34 14 solveBallTab1102)

/-- At the node `14` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1102 :
    solveBallOutputCheck 34 14 solveBallTab1102 solveBallNodeOut1102 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1103 : ℕ := kernel_nat% (solveBallGroup 34 15)

/-- At the node `15` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1103 : solveBallRowsCheck 34 15 solveBallTab1103 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1103 : ℕ :=
  kernel_nat% (solveBallBlock 34 15 solveBallTab1103)

/-- At the node `15` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1103 :
    solveBallOutputCheck 34 15 solveBallTab1103 solveBallNodeOut1103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
